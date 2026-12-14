import os
import sys

CERT_DIR = os.environ["CERTROOT"]
K_CAP = ["A", "E", "D", "C", "T", "B"]
K_NAME = [".a", ".e", ".d", ".c", ".t", ".b"]

def parse_manifest(path):
    levels = []
    cur = None
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            parts = line.strip().split()
            if not parts:
                continue
            tag = parts[0]
            if tag == "LEVEL":
                cur = {
                    "lev": int(parts[1]),
                    "stepX": int(parts[2]),
                    "stepY": int(parts[3]),
                    "pad": int(parts[4]),
                    "hasRefine": int(parts[5]) == 1,
                    "refAngle": int(parts[6]) == 1,
                    "pairs": [],
                    "steps": [],
                }
                levels.append(cur)
            elif tag == "PAIR":
                cur["pairs"].append((int(parts[1]), int(parts[2]), int(parts[3])))
            elif tag == "STEP":
                cur["steps"].append({
                    "name": parts[1],
                    "u": int(parts[2]),
                    "symFG": int(parts[3]) == 1,
                    "trivialZero": int(parts[4]) == 1,
                    "zeroVar": int(parts[5]),
                    "numChunks": int(parts[6]),
                })
    return levels

def step_state_expr(sname):
    if sname == "E": return "⟨allA, deadE, allD, allC, allT, allT, allB⟩"
    if sname == "A": return "⟨deadA, keepE, allD, allC, allT, allT, allB⟩"
    if sname == "D": return "⟨keepA, keepE, deadD, allC, allT, allT, allB⟩"
    if sname == "C": return "⟨keepA, keepE, keepD, deadC, allT, allT, allB⟩"
    if sname == "T": return "⟨keepA, keepE, keepD, keepC, deadT, allT, allB⟩"
    if sname == "B": return "⟨keepA, keepE, keepD, keepC, keepT, keepT, deadB⟩"
    if sname == "F": return "⟨keepA, keepE, keepD, keepC, deadF, keepT, keepB⟩"
    if sname == "G": return "⟨keepA, keepE, keepD, keepC, keepF, deadG, keepB⟩"
    raise ValueError(sname)

def gen_level_proof(info):
    lev = info["lev"]
    pfx = f"L{lev}"
    pair_map = {(k1, k2): cnt for (k1, k2, cnt) in info["pairs"]}
    out = []
    out.append("import Seven.KernelProof")
    out.append(f"import Seven.Cert.{pfx}_Dom")
    out.append(f"import Seven.Cert.{pfx}_LM")
    for (k1, k2, cnt) in info["pairs"]:
        for s in range(cnt):
            out.append(f"import Seven.Cert.{pfx}_G_{k1}_{k2}_{s}")
    for st in info["steps"]:
        if st["trivialZero"]:
            out.append(f"import Seven.Cert.{pfx}_U_{st['name']}_0")
        else:
            for ci in range(st["numChunks"]):
                out.append(f"import Seven.Cert.{pfx}_U_{st['name']}_{ci}")
            out.append(f"import Seven.Cert.{pfx}_U_{st['name']}_Union")
    if lev == 15:
        out.append("import Seven.Cert.L15_Final")
    out.append("")
    out.append("noncomputable section")
    out.append(f"namespace Seven.Cert.{pfx}")
    out.append("")
    out.append("def colsVec : Nat → List Col")
    out.append("  | 0 => colsA")
    out.append("  | 1 => colsE")
    out.append("  | 2 => colsD")
    out.append("  | 3 => colsC")
    out.append("  | 4 => colsT")
    out.append("  | _ => colsB")
    out.append("")

    # Per-pair ColKillConvex theorems
    for (k1, k2, cnt) in info["pairs"]:
        c1, c2 = K_CAP[k1], K_CAP[k2]
        out.append(f"theorem killOk_{k1}_{k2} : ∀ i (hi : i < cols{c1}.length),")
        out.append(f"    ColKillConvex {K_NAME[k1]} {K_NAME[k2]} stepY (cols{c1}[i]) cols{c2} (m{k1}{k2}.get i) := by")
        out.append(f"  apply combineGeoShards_sound colTreeOk{c1} zeroOk_{k1}_{k2}")
        if cnt == 1:
            out.append(f"  exact geoShardsOk_sound wf{c1} wf{c2} geoOk_{k1}_{k2}_0")
        else:
            out.append(f"  apply covEq_sound covUnion_{k1}_{k2}")
            # Build nested covLor_sound right-associated
            expr = f"(geoShardsOk_sound wf{c1} wf{c2} geoOk_{k1}_{k2}_{cnt-1})"
            for s in range(cnt - 2, -1, -1):
                expr = f"(covLor_sound (geoShardsOk_sound wf{c1} wf{c2} geoOk_{k1}_{k2}_{s}) {expr})"
            out.append(f"  exact {expr}")
        out.append("")

    # LevelMatsValid
    out.append("theorem lmValid : LevelMatsValid stepY colsVec lm where")
    out.append("  disj k hk := by")
    out.append("    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega")
    out.append("    rcases this with rfl | rfl | rfl | rfl | rfl | rfl")
    for k in range(6):
        out.append(f"    · exact colsDisjoint_of_groupsWf wf{K_CAP[k]}")
    out.append("  lenLt64 k hk := by")
    out.append("    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega")
    out.append("    rcases this with rfl | rfl | rfl | rfl | rfl | rfl")
    for k in range(6):
        out.append(f"    · exact lenLt64_of_groupsWf (by decide) wf{K_CAP[k]}")
    out.append("  blOk u hu i hi := by")
    out.append("    have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega")
    out.append("    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl")
    for u in range(7):
        ku = [0,1,2,3,4,4,5][u]
        out.append(f"    · simpa [LevelMats.getBL, lm, varShape, colsVec] using checkBLTree_eq blTreeOk{K_CAP[ku]} i hi")
    out.append("  blZeroOut u hu i hge hlt := by")
    out.append("    have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega")
    out.append("    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl")
    for u in range(7):
        ku = [0,1,2,3,4,4,5][u]
        out.append(f"    · exact blZeroOut_of_checkTreeZeroOutside blZero{K_CAP[ku]} i hge hlt")
    out.append("  killOk ku hku kv hkv hne i hi := by")
    out.append("    have h1 : ku = 0 ∨ ku = 1 ∨ ku = 2 ∨ ku = 3 ∨ ku = 4 ∨ ku = 5 := by omega")
    out.append("    have h2 : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 := by omega")
    out.append("    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl")
    for ku in range(6):
        for kv in range(6):
            if ku == kv and ku != 4:
                out.append("    · exfalso; rcases hne with h | h <;> exact absurd rfl h")
            elif (ku, kv) in pair_map:
                out.append(f"    · exact killOk_{ku}_{kv} i hi")
            else:
                out.append(f"    · exact ColKillConvex.zero {K_NAME[ku]} {K_NAME[kv]} stepY (cols{K_CAP[ku]}[i]) cols{K_CAP[kv]}")
    out.append("")

    # Per-step refutation theorems
    for st in info["steps"]:
        sn = st["name"]
        sym_s = "true" if st["symFG"] else "false"
        sexpr = step_state_expr(sn)
        out.append(f"theorem refute_{sn} : ∀ P x, ValidConfig7 stepY colsVec {sym_s} {sexpr} P x → False := by")
        out.append("  intro P x hvc")
        if st["trivialZero"]:
            out.append(f"  exact refute_by_zero (v := {st['zeroVar']}) (by decide) unsatZero_{sn} hvc")
        else:
            out.append(f"  apply refute_by_chunks (u := {st['u']}) (covUnion := uCovAll_{sn}) (by decide) uCovFull_{sn} _ hvc")
            out.append("  intro Q y hq")
            nch = st["numChunks"]
            expr = f"(branchChunksOk_sound lmValid unsatOk_{sn}_{nch-1} hq)"
            for ci in range(nch - 2, -1, -1):
                expr = f"(lor_testBit_false (branchChunksOk_sound lmValid unsatOk_{sn}_{ci} hq) {expr})"
            out.append(f"  exact {expr}")
        out.append("")

    # Main level cascade theorem
    out.append("theorem level_keep {P : Nat → Pose} {x : Nat → Nat}")
    out.append("    (hvc : ValidConfig7 stepY colsVec false ⟨allA, allE, allD, allC, allT, allT, allB⟩ P x) :")
    out.append("    ValidConfig7 stepY colsVec false ⟨keepA, keepE, keepD, keepC, keepT, keepT, keepB⟩ P x :=")
    out.append("  cascade_E_first partA partE partD partC partT partB")
    out.append("    refute_E refute_A refute_D refute_C refute_T refute_B hvc")
    out.append("")

    if lev == 15:
        out.append("theorem level15_final {P : Nat → Pose} {x : Nat → Nat}")
        out.append("    (hvc : ValidConfig7 stepY colsVec false ⟨allA, allE, allD, allC, allT, allT, allB⟩ P x) :")
        out.append("    (∃ two : Bool,")
        out.append("      (∃ xA, Cell (P 0) xA ∧ tight (goalA two) xA = true) ∧")
        out.append("      (∃ xE, Cell (P 1) xE ∧ near goalE 500000 1000000 xE = true) ∧")
        out.append("      (∃ xD, Cell (P 2) xD ∧ tight goalD xD = true) ∧")
        out.append("      (∃ xC, Cell (P 3) xC ∧ tight (goalC two) xC = true) ∧")
        out.append("      (∃ xF, Cell (P 4) xF ∧ tight goalF xF = true) ∧")
        out.append("      (∃ xG, Cell (P 5) xG ∧ tight (goalG two) xG = true) ∧")
        out.append("      (∃ xB, Cell (P 6) xB ∧ near goalB 3000000 625 xB = true)) ∨")
        out.append("    (∃ two : Bool,")
        out.append("      (∃ xA, Cell (swap45 P 0) xA ∧ tight (goalA two) xA = true) ∧")
        out.append("      (∃ xE, Cell (swap45 P 1) xE ∧ near goalE 500000 1000000 xE = true) ∧")
        out.append("      (∃ xD, Cell (swap45 P 2) xD ∧ tight goalD xD = true) ∧")
        out.append("      (∃ xC, Cell (swap45 P 3) xC ∧ tight (goalC two) xC = true) ∧")
        out.append("      (∃ xF, Cell (swap45 P 4) xF ∧ tight goalF xF = true) ∧")
        out.append("      (∃ xG, Cell (swap45 P 5) xG ∧ tight (goalG two) xG = true) ∧")
        out.append("      (∃ xB, Cell (swap45 P 6) xB ∧ near goalB 3000000 625 xB = true)) := by")
        out.append("  have hk := level_keep hvc")
        out.append("  rcases cascade_FG_final partF partG refute_F refute_G hk with h1 | h2")
        out.append("  · left")
        out.append("    exact checkFinalNear_sound finalNearOk killOk_0_3 killOk_0_4")
        out.append("      (h1.placed 0 (by decide)) (h1.inState 0 (by decide))")
        out.append("      (h1.placed 1 (by decide)) (h1.inState 1 (by decide))")
        out.append("      (h1.placed 2 (by decide)) (h1.inState 2 (by decide))")
        out.append("      (h1.placed 3 (by decide)) (h1.inState 3 (by decide))")
        out.append("      (h1.placed 4 (by decide)) (h1.inState 4 (by decide))")
        out.append("      (h1.placed 5 (by decide)) (h1.inState 5 (by decide))")
        out.append("      (h1.placed 6 (by decide)) (h1.inState 6 (by decide))")
        out.append("      (h1.apart 0 3 (by decide) (by decide) (by decide))")
        out.append("      (h1.apart 0 5 (by decide) (by decide) (by decide))")
        out.append("  · right")
        out.append("    exact checkFinalNear_sound finalNearOk killOk_0_3 killOk_0_4")
        out.append("      (h2.placed 0 (by decide)) (h2.inState 0 (by decide))")
        out.append("      (h2.placed 1 (by decide)) (h2.inState 1 (by decide))")
        out.append("      (h2.placed 2 (by decide)) (h2.inState 2 (by decide))")
        out.append("      (h2.placed 3 (by decide)) (h2.inState 3 (by decide))")
        out.append("      (h2.placed 4 (by decide)) (h2.inState 4 (by decide))")
        out.append("      (h2.placed 5 (by decide)) (h2.inState 5 (by decide))")
        out.append("      (h2.placed 6 (by decide)) (h2.inState 6 (by decide))")
        out.append("      (h2.apart 0 3 (by decide) (by decide) (by decide))")
        out.append("      (h2.apart 0 5 (by decide) (by decide) (by decide))")
        out.append("")

    out.append(f"end Seven.Cert.{pfx}")
    out.append("end")
    path = os.path.join(CERT_DIR, f"{pfx}_Proof.lean")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(out) + "\n")
    print(f"Wrote {path}")

def main():
    manifest = os.path.join(CERT_DIR, "manifest.txt")
    levels = parse_manifest(manifest)
    for info in levels:
        gen_level_proof(info)

if __name__ == "__main__":
    main()
