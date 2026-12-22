import Ternary.DawnDimScale

/-! The support problem can be reduced to dimensions depending only
on the number of occurrences, even when the ambient cube is large. -/
namespace Ternary.DawnDim
open Lower Chart CometCore
open scoped Classical
set_option maxHeartbeats 1200000

variable {α : Type} {d k : Nat} {C V : List (Box d)}

private theorem tallyAt (L : List α) (b : α → Box k) (t : Point k) :
    tally (L.map b) t = total L (fun a => hit (b a) t) := by
  simp [tally,total,Function.comp_def]

private theorem sameSum (L : List α) (f g : α → Nat) (h : ∀ a ∈ L, f a = g a) :
    total L f = total L g :=
  Nat.le_antisymm (total_le L f g (fun a m => Nat.le_of_eq (h a m)))
    (total_le L g f (fun a m => Nat.le_of_eq (h a m).symm))

theorem rootedMap (r : Rooted C V) (c : Box d → Box k)
    (p : Compression (C++V) id c) : Rooted (C.map c) (V.map c) := by
  have h (t : Point k) : ∃ x, tally (C.map c) t = tally C x ∧ tally (V.map c) t = tally V x := by
    obtain ⟨x,m⟩ := p.lift t
    rw [tallyAt,tallyAt]
    exact ⟨x,sameSum C _ (fun a => hit a x) (fun a ha => m a (List.mem_append.mpr (.inl ha))),
      sameSum V _ (fun a => hit a x) (fun a ha => m a (List.mem_append.mpr (.inr ha)))⟩
  refine ⟨by simpa using r.width,?_,?_⟩
  · intro t;obtain ⟨x,e,_⟩ := h t;rw [e];exact r.hits x
  intro t;obtain ⟨x,e,g⟩ := h t;rw [e,g];exact r.odd x

private theorem localTwice (C V : List (Box d)) :
    LocalRule (C++V) (fun x => total C x / 2) := by
  constructor
  · simp [total_const]
  intro f g h
  change total C f / 2 = total C g / 2
  rw [sameSum C f g (fun a m => h a (List.mem_append.mpr (.inl m)))]

theorem billMap (c : Box d → Box k) (p : Compression (C++V) id c) :
    2^k * CometCore.bill C = 2^d * CometCore.bill (C.map c) := by
  have y := p.scale _ (localTwice C V)
  have e : test c (fun x => total C x / 2) = inner (C.map c) := by
    funext x;rw [inner,tallyAt];rfl
  unfold score at y
  rw [e] at y
  exact y

theorem transfer (c : Box d → Box k) (p : Compression (C++V) id c) :
    Safe (C.map c) ↔ Safe C := by
  have e := billMap c p
  unfold Safe
  rw [List.length_map]
  constructor
  · intro y
    have z := Nat.mul_le_mul_left (2^d) y
    rw [Nat.mul_add,Nat.mul_comm (2^d) (2^k),Nat.mul_left_comm (2^d) (2^k),←e] at z
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
    rw [Nat.mul_add];exact z
  intro y
  have z := Nat.mul_le_mul_left (2^k) y
  rw [Nat.mul_add,Nat.mul_comm (2^k) (2^d),Nat.mul_left_comm (2^k) (2^d),e] at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add];exact z

theorem compact (h : Obstruction C V) :
    ∃ k, ∃ A U : List (Box k), k+1 ≤ C.length ∧ A.length = C.length ∧
      Rooted A U ∧ U.length = 1 ∧ ¬ Safe A ∧ 2^k * CometCore.bill C = 2^d * CometCore.bill A := by
  have q : ∃ a, a ∈ C++V := by
    obtain ⟨v,e⟩ := List.length_eq_one_iff.mp h.2.1
    exact ⟨v,by simp [e]⟩
  obtain ⟨j,c,e,y⟩ := compress id q
  refine ⟨j,C.map c,V.map c,by rw [e];exact effective h,by simp,rootedMap h.1 c y,
    by simp [h.2.1],fun t => h.2.2.2.2.1 ((transfer c y).mp t),billMap c y⟩

theorem obstructionReduction (h : Obstruction C V) :
    ∃ k, ∃ A U : List (Box k), k+1 ≤ C.length ∧ A.length ≤ C.length ∧ Obstruction A U := by
  obtain ⟨j,A,U,q,e,r,_,y,_⟩ := compact h
  have z := h.2.2.2.2.2.1
  obtain ⟨P,W,g,t⟩ := descent r (by omega) y
  exact ⟨j,P,W,q,by omega,g⟩

/-- To rule out violations on all nonempty rooted lists of size at most
m, it suffices to rule out obstructions in dimensions strictly below m. -/
theorem finiteReduction {m : Nat}
    (test : ∀ j, j < m → ∀ A U : List (Box j), A.length ≤ m → ¬Obstruction A U)
    (r : Rooted C V) (pos : 0 < C.length) (n : C.length ≤ m) : Safe C := by
  apply Classical.byContradiction;intro y
  obtain ⟨P,W,g,t⟩ := descent r pos y
  obtain ⟨j,A,U,q,v,h⟩ := obstructionReduction g
  exact test j (by omega) A U (by omega) h

end Ternary.DawnDim
