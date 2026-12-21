import Ternary.RingBudgetBlocks

/-! Reverse counting on ordinary three-change cells. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y z u : Window d}
  {b c : Box d}

def Fan (x y : Window d) (i j k : Fin d) :=
  ∀ u, (u=i ∨ u=j ∨ u=k → axis x u ≠ none ∧ axis y u ≠ none ∧ axis x u ≠ axis y u) ∧
    (¬(u=i ∨ u=j ∨ u=k) → axis y u = axis x u)

def Tri (L : List (Box d)) (x y : Window d) :=
  ∃ b c i j k, Centre L x b c ∧ Regular L x b ∧ Regular L x c ∧
    Quiet L x b ∧ Quiet L x c ∧ HubBox.Triangle L x b i j k ∧ Fan x y i j k

noncomputable def third (L : List (Box d)) (y x : Window d) :=
  if 21 < Junction.bill L x ∧ Tri L x y then 1 else 0

noncomputable def triples (L : List (Box d)) (x : Window d) :=
  census 1 1 (fun y => dark L y * third L y x)

private theorem entries (f : Window d → Nat) {D : List (Window d)}
    (nd : D.Nodup) (z : ∀ y ∈ D, f y = 1) : D.length ≤ census 1 1 f := by
  induction D generalizing f with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp nd
    let g := fun y => if y=v then 0 else f y
    have a := ih g t (by
      intro y p
      have ne : y ≠ v := fun q => n (q ▸ p)
      simp [g,ne,z y (List.mem_cons_of_mem _ p)])
    have l (y) : (if y=v then 1 else 0) + g y ≤ f y := by
      by_cases e : y=v
      · subst y;simp [g,z v (by simp)]
      simp [e,g]
    have p := census_mono 1 1 l
    rw [census_add] at p
    have := delta v
    rw [List.length_cons];omega

theorem triple_list (e : 21 < Junction.bill L x) {D : List (Window d)}
    (nd : D.Nodup) (z : ∀ y ∈ D, 4 ≤ count L y ∧ Tri L x y) :
    D.length ≤ triples L x := by
  apply entries _ nd;intro y p
  simp [dark,third,e,(z _ p).1,(z _ p).2]

end Ternary.Active.Refine.Foot.Offset.Front.Purse
