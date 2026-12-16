import Sweep
open Staircase Real Set
namespace Cert
noncomputable section
set_option maxHeartbeats 2000000
variable {n : ℕ} {P Q : Placement n} {bs : List Bar} {a : Bar}

def batchMoves (n : ℕ) (bs : List Bar) (M : ℕ) : ℕ → List (Move n)
  | 0 => []
  | j+1 => batchMoves n bs M j ++ sweepMoves n bs M n

theorem spinResult {M : ℕ} (hn : 3 ≤ n) (hg : Good n bs) (hf : Fits P bs)
    (spec : Spec n bs M) :
    Result P (bs.map (spiral n)) (M*bs.length) (batchMoves n bs M M) := by
  have rounds (j : ℕ) :
      ∃ Q, Path P Q (j*bs.length) (batchMoves n bs M j) ∧ Located Q bs (fun _ => (j:ℝ)*delta M) := by
    induction j with
    | zero =>
      refine ⟨P,by simp [batchMoves,Path.nil],?_⟩
      intro i p hp
      obtain ⟨a,ha,e,h⟩ := hf i p hp
      exact ⟨a,ha,e,p,h,by simp⟩
    | succ j ih =>
      obtain ⟨Q,hQ,hf'⟩ := ih
      obtain ⟨R,hR,hr⟩ := oneRound hn hg spec _ hf' n le_rfl
      have he : before bs n = bs.length := by
        unfold before
        rw [List.filter_eq_self.mpr (fun a ha => decide_eq_true (hg.1 a ha))]
      rw [he] at hR
      refine ⟨R,by rw [Nat.succ_mul]; exact hQ.join hR,?_⟩
      intro i p hp
      simpa [angle,i.isLt,add_mul] using hr i p hp
  obtain ⟨Q,hQ,hf'⟩ := rounds M
  have hm : 0 < (M:ℝ) := by exact_mod_cast spec.pos
  have e : (M:ℝ)*delta M = π/2 := by unfold delta; field_simp
  rw [e] at hf'
  refine ⟨⟨?_,?_⟩,Q,hQ,sweepValid hn hg spec hf' ?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hg.1 b hb
  · rw [List.map_map]
    exact hg.2
  · intro i j _
    exact ⟨le_rfl,by rw [sub_self]; unfold delta; positivity⟩
  · intro i p hp
    obtain ⟨a,ha,eq,q,hq,rfl⟩ := hf' i p hp
    obtain ⟨hh,hx⟩ := spec.shape a ha
    refine ⟨spiral n a,List.mem_map_of_mem ha,eq,?_⟩
    simp [InBar,mid,spiral,rx,ry,d,B] at hq ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end
end Cert
