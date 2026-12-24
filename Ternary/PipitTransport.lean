import Ternary.PipitLower

/-! Transport proper boxes through axis permutations and independent alphabet bijections. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

theorem lit_congr {c : Crate} (e : ∀ i ∈ I, b i = c i) (x : W) :
    lit I b x = lit I c x := by
  induction I with
  | nil => rfl
  | cons i J ih =>
    rw [lit,lit,e i List.mem_cons_self,ih (fun _ hj => e _ (List.mem_cons_of_mem _ hj))]

theorem side_lift {c : Z → Z} (hc : Bij c) (a : Side) :
    ∃ u, ∀ t, Side.hit u t = a.hit (c t) := by
  have e (x y) : c x = c y ↔ x = y := ⟨hc.1 x y,congrArg c⟩
  cases a with
  | one v =>
    obtain ⟨u,rfl⟩ := hc.2 v
    exact ⟨.one u,fun x => by simp [Side.hit,e]⟩
  | omitOne v =>
    obtain ⟨u,rfl⟩ := hc.2 v
    exact ⟨.omitOne u,fun x => by simp [Side.hit,e]⟩

theorem pull {c : Alphabet} (d : I.Nodup) (g : GoodColours I c) (a : Box I.length) :
    ∃ b, ∀ t, lit I b t = hit a (Oriole.read c I t) := by
  induction I with
  | nil => exact ⟨fun _ => .one 0,fun _ => rfl⟩
  | cons i J ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp d
    obtain ⟨u,q⟩ := side_lift (g i List.mem_cons_self) a.1
    obtain ⟨v,h⟩ := ih d (fun _ hj => g _ (List.mem_cons_of_mem i hj)) a.2
    let b : Crate := fun k => if i=k then u else v k
    refine ⟨b,?_⟩
    intro t
    have z : lit J b t = lit J v t := lit_congr (I:=J) (b:=b) (c:=v) (fun k hk =>
      ite_eq_right (fun (e : i=k) => no (e.symm ▸ hk))) t
    change (b i).hit (t i) * lit J b t =
      a.1.hit (c i (t i)) * hit a.2 (Oriole.read c J t)
    rw [z,h,show b i = u from ite_eq_left rfl,q]

theorem pull_list {c : Alphabet} (d : I.Nodup) (g : GoodColours I c)
    (C : List (Box I.length)) : ∃ M, M.length = C.length ∧
      ∀ t, visits I M t = tally C (Oriole.read c I t) := by
  induction C with
  | nil => exact ⟨[],rfl,fun _ => rfl⟩
  | cons a A ih =>
    obtain ⟨b,q⟩ := pull d g a
    obtain ⟨N,l,w⟩ := ih
    refine ⟨b::N,by simp [l],?_⟩
    intro t
    change lit I b t + visits I N t = hit a (Oriole.read c I t) + tally A (Oriole.read c I t)
    rw [q,w]

def Realized (I : Ax) (L : Fam) (q : Nat) :=
  ∃ M : Cargo, Fits I L M ∧ L.length + M.length = 2^I.length + 1 + q

theorem cycle_bound (r : IsCycle I L) (n : 3 ≤ I.length) (d : I.Nodup) :
    Realized I L 0 := by
  obtain ⟨J,p,c,g,w⟩ := r.equivalent
  obtain ⟨M,l,u⟩ := pull_list (p.nodup_iff.mp d) g (Cycle.masks J.length)
  refine ⟨M,?_,?_⟩
  · intro t
    rw [w,visits_perm p,u]
    exact Cycle.certificate _
  · have e := Cycle.len_masks J.length (by rw [←p.length_eq];omega)
    rw [l,r.size,p.length_eq]
    omega

end Ternary.Pipit
