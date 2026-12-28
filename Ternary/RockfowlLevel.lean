import Ternary.RockfowlPascal

/-! Minimum partitions have binomial ranks in all dimensions. -/
namespace Ternary.Rockfowl
open Lower Chart
set_option maxHeartbeats 2580000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Active SupportCode
variable {d : Nat} {U : List (Box d)} {α : Type}

theorem histogram {k : Nat}
    (h : ∀ x, Active.count U x=k) (r : Nat) :
    C U r = k*LimeEnergy.choose d r := by
  have q : flat U k id (fun _ => 1) := by
    intro x
    simpa only [Active.count,id_eq,Nat.one_mul] using h x
  simpa only [C,entry,id_eq,Nat.one_mul] using pascal q r

theorem minimal (h : ∀ x, tally U x=1) (n : U.length=2^d) (r : Nat) :
    C U r=LimeEnergy.choose d r := by
  simpa only [Nat.one_mul] using histogram (Peak.marks h n) r

theorem level {S M : List (Box d)} (h : Mixed S M)
    (l : 0<d) (q : d≤6) (n : S.length+M.length≤2^d) :
    S.length=0 ∧ M.length=2^d ∧ ∀ r, C M r=LimeEnergy.choose d r := by
  have e : S.length=0 ∧ M.length=2^d := by
    by_cases y : d≤5
    · have p := Laughingthrush.lower5 h l y
      have u := Aracari.through6 h q
      have t := Nat.mul_le_mul_left (Hillstar.rate d) n
      omega
    · have w : d=6 := by omega
      subst d
      exact ⟨(level64 h n).1,(level64 h n).2.1⟩
  refine ⟨e.1,e.2,minimal ?_ e.2⟩
  intro x
  have y := h x
  rw [List.length_eq_zero_iff.mp e.1] at y
  change 0+2*tally M x=2 at y
  omega

theorem rank6 {A U : List (Box 6)} (h : Mixed A U) (n : A.length+U.length=64) :
    A.length=0 ∧ C U 0=1 ∧ C U 1=6 ∧ C U 2=15 ∧ C U 3=20 ∧
      C U 4=15 ∧ C U 5=6 ∧ C U 6=1 := by
  obtain ⟨a,_,q⟩ := level h (by decide) (by decide) (Nat.le_of_eq n)
  exact ⟨a,q 0,q 1,q 2,q 3,q 4,q 5,q 6⟩

end Ternary.Rockfowl
