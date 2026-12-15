import Lean.Elab.Term
import Seven.KernelCore

/- Only builds constructor terms and natural number literals. No proofs are read. -/
open Lean
namespace RowInput

private partial def unpack (b : ByteArray) (p n : Nat) : Nat :=
  if n ≤ 8 then
    Id.run do
      let mut a := 0
      for i in [:n] do
        a := a * 256 + (b.get! (p+n-1-i)).toNat
      return a
  else
    let m := n / 2
    (unpack b p m) ||| ((unpack b (p+m) (n-m)) <<< (8*m))

private partial def tree (b : ByteArray) (p depth : Nat) : Except String (Expr × Nat) := do
  if p+4 > b.size then throw "missing row length"
  let n := unpack b p 4
  let mut q := p+4
  if n == 0xffffffff then
    if depth == 0 then throw "trie too deep"
    let mut e := mkApp (mkConst ``Seven.T16.node) (mkConst ``Nat)
    for _ in [:16] do
      let (x,r) ← tree b q (depth-1)
      e := mkApp e x
      q := r
    return (e,q)
  if q+n > b.size then throw "short row"
  return (mkApp2 (mkConst ``Seven.T16.leaf) (mkConst ``Nat) (mkRawNatLit (unpack b q n)), q+n)

elab "readRows% " path:str : term => do
  let b ← IO.FS.readBinFile path.getString
  match tree b 0 8 with
  | .error s => throwError s
  | .ok (e,q) =>
    if q != b.size then throwError "extra data"
    return e
end RowInput
