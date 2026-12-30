import Ternary.StripeheadRemove

/-! No conflict among all centres in a colour class. -/
namespace Ternary.Stripehead
open Cycle Lift
set_option maxHeartbeats 6430000
set_option maxRecDepth 6436

open Maskedowl Harlequin Queenbird
variable {α : Type} {d h : Nat}

def monochrome (P : Pack d) (h : Nat) (C : List P.Key) :=
  ∀ a ∈ C, ∀ b ∈ C, Same h (P.fst a) (P.fst b) ∧ Same (h-1) (P.snd a) (P.snd b)

theorem together {P : Pack d} (v : Valid P) (w : safe P h)
    {C : List P.Key} (n : C.Nodup) (m : monochrome P h C)
    (u : ∀ a ∈ C, a ∈ P.keys) : (C.flatMap (full P)).Nodup := by
  induction C with
  | nil => simp
  | cons a C ih =>
    obtain ⟨a0,c⟩ := List.nodup_cons.mp n
    have allC : ∀ y ∈ C, y∈a::C := fun _ k => List.mem_cons_of_mem _ k
    have t := ih c (fun x e y f => m x (allC x e) y (allC y f))
      (fun x e => u x (allC x e))
    rw [List.flatMap_cons]
    apply seam (v.fit a (u a (by simp))).1 t
    intro z i j
    obtain ⟨b,f,k⟩ := List.mem_flatMap.mp j
    have ⟨p,q⟩ := m a (by simp) b (allC b f)
    have e : a=b := w (z:=z) i k p q
    exact a0 (e.symm ▸ f)

theorem leftover {P : Pack d} (v : Valid P) (w : safe P h)
    {C : List P.Key} (n : C.Nodup) (m : monochrome P h C)
    (u : ∀ a ∈ C, a ∈ P.keys) :
    ∃ R : List P.Key, 2^d = (C.flatMap (full P)).length+R.length ∧
      ∀ x, 1 = tally ((C.flatMap (full P)).map P.box) x + tally (R.map P.box) x := by
  have inc : ∀ a∈C.flatMap (full P), a∈P.keys := by
    intro a e
    obtain ⟨b,c,f⟩ := List.mem_flatMap.mp e
    exact (v.fit b (u b c)).2 _ f
  obtain ⟨R,e,f⟩ := remove P.box (together v w n m u) inc
  exact ⟨R,v.size.symm.trans e,fun x => (v.tiles x).symm.trans (f x)⟩

end Ternary.Stripehead
