import Ternary.SereinPairStripe

/-! Surjectivity and a partner in the kernel. -/
namespace Ternary.SereinPair
open Cycle Lift
set_option maxHeartbeats 11360000
set_option maxRecDepth 11366

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {U : G k → V d} {v : V d}
open SereinEntry (Linear Free Iso Orth Frame)
variable {P : V d → G n}
open SereinTail (Probe Good)
open SereinClean (Family Valid rating)
theorem onto (x : Point d) (b : G d) : ∃ v, stripe x v=b := by
  induction d with
  | zero => exact ⟨base 0,rfl⟩
  | succ d ih =>
    obtain ⟨v,h⟩ := ih x.2 b.2
    have z : ∀ a u, ∃ c e, read a c e=u := by decide
    obtain ⟨c,e,t⟩ := z x.1 b.1
    exact ⟨join c e v,Prod.ext t h⟩

theorem formJoin (a b : Bool) (z : V d) (v : V (d+1)) :
    form (join a b z) v=(((a && v.2.1) ^^ (b && v.1.1)) ^^ form z (tail v)) := by
  simp only [form,join,dot,tail]
  exact (show ∀ p q r s : Bool, ((p ^^ q) ^^ (r ^^ s))=((p ^^ r) ^^ (q ^^ s))
    by decide) _ _ _ _

theorem partner (x : Point d) (v : V d) (h : stripe x v≠zeroG d) :
    ∃ z, stripe x z=zeroG d ∧ form z v=true := by
  induction d with
  | zero => exact False.elim (h rfl)
  | succ d ih =>
    by_cases e : read x.1 v.1.1 v.2.1=false
    · obtain ⟨z,m,t⟩ := ih x.2 (tail v) (fun p => h (Prod.ext e p))
      refine ⟨join false false z,Prod.ext ?_ m,?_⟩
      · change read x.1 false false=false
        simp [read]
      rw [formJoin,t]
      simp
    have a : ∀ j c f, read j c f≠false →
        ∃ y u, read j y u=false ∧ ((y && f) ^^ (u && c))=true := by decide
    obtain ⟨y,u,p,q⟩ := a _ _ _ e
    refine ⟨join y u (base d),Prod.ext p (zero x.2),?_⟩
    rw [formJoin,q,SereinForm.flip (base d),SereinForm.flat]
    rfl

end Ternary.SereinPair
