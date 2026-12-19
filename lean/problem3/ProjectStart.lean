import East
namespace GridWalk.Shadow
open Compact Gates Distance

-- Only the two gates can have a mark pointing off the eastern board.
def restrict (a : Nat) :=
  let t := (a >>> 480) <<< 480
  let t := Packed.put t 54 (Packed.get a 54)
  let t := Packed.put t 52 (keep (Packed.get a 52))
  Packed.put t 44 (keep (Packed.get a 44))

theorem tail_get (a p : Nat) (hp : 60 ≤ p) :
    Packed.get ((a >>> 480) <<< 480) p = Packed.get a p := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Packed.bit, Packed.bit, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  rw [show 480 + (8*p + k - 480) = 8*p+k by omega]
  simp [show 8*p+k ≥ 480 by omega]

theorem keep_lt (a : Nat) (hp : a < 256) : keep a < 256 := by
  unfold keep; split <;> omega

theorem restrict_view {s : Position} {m : Nat} (h : Regular m s) :
    MemView s.m (restrict s.m) := by
  intro p hp bp
  unfold restrict
  dsimp only
  rw [Packed.get_put _ _ _ _ (keep_lt _ (Packed.lt _ _)),
      Packed.get_put _ _ _ _ (keep_lt _ (Packed.lt _ _)),
      Packed.get_put _ _ _ _ (Packed.lt _ _)]
  by_cases a : p = 44
  · subst p; rfl
  by_cases b : p = 52
  · subst p; rfl
  have hg : gate p = 0 := by simp [gate,a,b]
  have he : keep (Packed.get s.m p) = Packed.get s.m p := by
    by_cases hn : Packed.get s.m p = 0
    · rw [hn]; rfl
    have hb := (crossing hp (h.marks p hp hn)).1 (by simp [reserved,bp,hg])
    simp [keep,hb]
  rw [he]
  by_cases c : p = 54
  · subst p; rfl
  have big : 60 ≤ p := by simpa [board,a,b,c] using bp
  simp [a,b,c,tail_get _ _ big]

def project (m : Nat) (s : Position) : East :=
  ⟨m,⟨zone s.v,restrict s.m,sort (s.ps.filter (reserved m)),0,s.goals⟩⟩

theorem represents_project {s : Position} {m : Nat} (h : Regular m s) :
    Represents s (project m s) :=
  ⟨rfl,restrict_view h,(sort_perm _).symm,rfl⟩

#print axioms represents_project
end GridWalk.Shadow
