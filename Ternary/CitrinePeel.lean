import Ternary.DesertlarkKernel

/-! Deleting one target and at least two discounted rows. -/
namespace Ternary.Citrine
open Lower Chart
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open scoped Classical
open Desertlark Fantailshrike Longbill Crowtit Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {t : Window d → α} {a b : α} {P : List α}
variable {f : Window d → Int} {G E B : Window d → Prop}
noncomputable def size (G : Window d → Prop) := census 1 1 (ind G)

theorem one (x : Window d) : size (fun y => y=x)=1 := by
  let V := (grid d).filter fun y => decide (y=x)
  have n : V.Nodup := List.filter_sublist.nodup (grid_nodup d)
  have l : x∈V := List.mem_filter.mpr ⟨grid_mem x,by simp⟩
  have h (y) (u : y∈V) : y=x := of_decide_eq_true (List.mem_filter.mp u).2
  unfold size
  rw [← enum]
  change V.length=1
  clear_value V
  cases V with
  | nil => contradiction
  | cons y V =>
    have m := h y (.head _)
    subst y
    cases V with
    | nil => rfl
    | cons z V =>
      have e := h z (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      subst z
      exact False.elim ((List.nodup_cons.mp n).1 (.head _))

theorem remove (m : G y) : size G=size (fun v => G v ∧ v≠y)+1 := by
  rw [← one y]
  unfold size
  rw [← census_add]
  apply congrArg (census 1 1)
  funext v
  by_cases e : v=y
  · subst v
    simp [ind,m]
  simp [ind,e]

theorem sub {H : Window d → Prop} (m : ∀ y, H y → G y) : size H≤size G := by
  apply census_mono
  intro y
  by_cases j : H y
  · simp [ind,j,m _ j]
  simp [ind,j]

theorem peel {u v : Window d} (e : u≠v) (a : B u) (b : B v)
    (i : Step q u y) (j : Step q v y) :
    size (fun z => B z ∧ ¬Step q z y)+2 ≤ size B := by
  have r := remove a
  have s := remove (G:=fun z => B z ∧ z≠u) (y:=v) ⟨b,Ne.symm e⟩
  have h : size (fun z => B z ∧ ¬Step q z y) ≤
      size (fun z => (B z ∧ z≠u) ∧ z≠v) := by
    apply sub
    intro z l
    exact ⟨⟨l.1,fun k => l.2 (k.symm ▸ i)⟩,fun k => l.2 (k.symm ▸ j)⟩
  omega

end Ternary.Citrine
