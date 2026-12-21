import Ternary.SpanPayClaims

/-! Ordinary four-change receipts at regular crossings. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y z u : Window d}
  {b c : Box d}


def Quad (L : List (Box d)) (x y : Window d) :=
  ∃ i, Gold L i x ∧ ∀ j, (Gold L j x ∧ j ≠ i →
    axis x j ≠ none ∧ axis y j ≠ none ∧ axis x j ≠ axis y j) ∧
    (¬(Gold L j x ∧ j ≠ i) → axis y j = axis x j)

def RegularPeak (L : List (Box d)) (x : Window d) := ∃ b c, HubBox.Peak L x b c

noncomputable def fourth (L : List (Box d)) (y x : Window d) :=
  if RegularPeak L x ∧ Quad L x y then 1 else 0

noncomputable def fours (L : List (Box d)) (x : Window d) :=
  census 1 1 (fun y => dark L y * fourth L y x)

noncomputable def fifth (L : List (Box d)) (y x : Window d) :=
  if RegularPeak L x ∧ Far L x y then 1 else 0

noncomputable def fives (L : List (Box d)) (x : Window d) :=
  census 1 1 (fun y => dark L y * fifth L y x)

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


theorem four_list (h : HubBox.Peak L x b c) {D : List (Window d)}
    (nd : D.Nodup) (z : ∀ y ∈ D, 4 ≤ count L y ∧ Quad L x y) :
    D.length ≤ fours L x := by
  apply entries _ nd;intro y p
  simp [dark,fourth,show RegularPeak L x from ⟨_,_,h⟩,(z _ p).1,(z _ p).2]

theorem far_equal (h : HubBox.Peak L x b c) :
    fives L x = distance L x := by
  have a : 21 < Junction.bill L x := by
    rw [(extreme h.cov h.cap h.pair h.high h.rb h.rc h.qb h.qc).2.1];decide
  simp [fives,distance,fifth,winners,a,show RegularPeak L x from ⟨_,_,h⟩]


end Ternary.Active.Refine.Foot.Offset.Front.Purse
