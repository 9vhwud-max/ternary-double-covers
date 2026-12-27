import Ternary.VireoTail

namespace Ternary.Xantus
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Skua Dotterel Hoatzin
variable {d a z t : Nat} {L R : List (Box d)} {b e : Box d}
  {I J : List (Fin d)} {c v : Window d} {i j : Fin d} {x y : Ink}

/-! Distances counted across the whole marked list. -/

section
/-- Number of ordered pairs of marks separated on one coordinate. -/
def crossed (R : List (Box d)) (i : Fin d) :=
  total R (fun b => total R (fun e => diff (axis b i) (axis e i)))

theorem by_column (R : List (Box d)) (J : List (Fin d)) :
    total J (crossed R) = total R (fun b => total R (Plover.distance J b)) := by
  unfold crossed Plover.distance
  rw [transpose]
  exact equal_on _ (fun b _ => (transpose J R (fun i e => diff (axis b i) (axis e i))))

theorem absent_diagonal {α : Type} (g : α → Nat) {b : α} {X : List α}
    (hb : b∈X) (hd : g b=0) (hc : ∀ e∈X, g e≤t) :
    total X g + t ≤ t*X.length := by
  induction X with
  | nil => contradiction
  | cons a X ih =>
    have h := fun e he => hc e (List.mem_cons_of_mem a he)
    rw [total_cons,List.length_cons,Nat.mul_succ]
    rcases List.mem_cons.mp hb with rfl|hm
    · have he := total_le X g (fun _ => t) h
      rw [total_const] at he
      omega
    have := ih hm h
    have := hc a List.mem_cons_self
    omega

theorem self_zero (b : Box d) (J : List (Fin d)) : Plover.distance J b b=0 := by
  have h (i : Fin d) : diff (axis b i) (axis b i)=0 := by
    cases axis b i <;> simp [diff]
  simp only [Plover.distance,h,total_const,Nat.zero_mul]

theorem subfamily (hr : R⊆units L v) (J : List (Fin d)) :
    total J (crossed R) + Vireo.diameter L J v*R.length ≤
      Vireo.diameter L J v * R.length^2 := by
  let t := Vireo.diameter L J v
  have h (b) (hb : b∈R) : total R (Plover.distance J b)+t ≤ t*R.length :=
    absent_diagonal _ hb (self_zero b J)
      (fun _ he => Vireo.diameter_le.mp (Nat.le_refl t) b (hr hb) _ (hr he))
  have hh := total_le R _ _ h
  rw [total_plus,total_const,total_const,←by_column] at hh
  rw [Nat.pow_two,←Nat.mul_assoc]
  exact hh

theorem joint (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    total J (crossed (units L v)) + Vireo.diameter L J v*countAt L v ≤
      Vireo.diameter L J v * (countAt L v)^2 :=
  subfamily (R:=units L v) (fun _ h => h) J
end

/-! The two colours remaining at an occupied letter. -/

section
variable {w : Ink}

theorem two_colours (hp : ∀ b∈R, isPair (axis b i)=1 ∧ (axis b i).hit x=1)
    (hy : x≠y) (hw : x≠w) (hyw : y≠w) :
    (total R (tagn i y)+total R (tagn i w)=R.length) ∧
    crossed R i=2*total R (tagn i y)*total R (tagn i w) := by
  have h (b) (hb : b∈R) : axis b i=.omitOne y ∨ axis b i=.omitOne w := by
    obtain ⟨p,q⟩ := hp b hb
    cases he : axis b i with
    | one a => simp [he,isPair] at p
    | omitOne a =>
      have ha : x≠a := by simpa [he,Side.hit] using q
      have t : ∀ x y w a : Fin 3, x≠y → x≠w → y≠w → x≠a → a=y ∨ a=w := by decide +kernel
      rcases t x y w a hy hw hyw ha with rfl|rfl <;> simp
  have ht (b) (hb : b∈R) : tagn i y b+tagn i w b=1 := by
    rcases h b hb with h|h <;> simp [tagn,h,Side.hit,hyw,Ne.symm hyw]
  have hq (b) (hb : b∈R) (e) (he : e∈R) :
      diff (axis b i) (axis e i)=tagn i y b*tagn i w e+tagn i w b*tagn i y e := by
    rcases h b hb with p|p <;> rcases h e he with q|q <;>
      simp [diff,p,q,tagn,Side.hit,hyw,Ne.symm hyw]
  constructor
  · rw [←total_plus,equal_on R ht,total_const,Nat.one_mul]
  unfold crossed
  have he (b) (hb : b∈R) : total R (fun e => diff (axis b i) (axis e i)) =
      total R (tagn i w)*tagn i y b+total R (tagn i y)*tagn i w b := by
    rw [equal_on R (hq b hb),total_plus,total_scale,total_scale]
    grind
  rw [equal_on R he,total_plus,total_scale,total_scale]
  grind

theorem in_child (h : Cell L J v) (hi : i∈J) (x : Ink) :
    units L (child v i x)=sliceEdges (edges L (put v i none) i) i x := by
  let p := put v i none
  have ht : axis p i=none := axis_put_self _ _ _
  have hz := h.clean i hi p ((same J v).update hi _) ht
  have he : child v i x=child p i x := by unfold p child; rw [put_twice]
  rw [he,child_edges L p hz i ht]

theorem label_count (E : List (Box d)) (i : Fin d) (x y : Ink) (ne : x ≠ y)
    (hp : ∀ b∈E, isPair (axis b i)=1) :
    total (sliceEdges E i x) (tagn i y)+(sliceEdges E i y).length=E.length := by
  induction E with
  | nil => rfl
  | cons b E ih =>
    have h := ih (fun a ha => hp a (List.mem_cons_of_mem b ha))
    have hb := hp b List.mem_cons_self
    cases e : axis b i with
    | one a => simp [e,isPair] at hb
    | omitOne a =>
      by_cases ha : y=a
      · subst a
        simp [sliceEdges,tagn,e,Side.hit,ne] at h ⊢
        omega
      · by_cases hx : x=a <;> simp [sliceEdges,tagn,e,Side.hit,ha,hx] at h ⊢ <;> omega

theorem labels (h : Cell L J v) (hi : i∈J) (hx : axis v i=some x) (hy : x≠y) :
    total (units L v) (tagn i y)+2*halfAt L (child v i y)=loadAt L v i := by
  have he : child v i x=v := by
    have := (restored v i x hx).2
    unfold child at this ⊢
    rwa [put_twice] at this
  have hg := label_count _ _ _ _ hy (edge_pair L (put v i none) i)
  rw [←in_child h hi,he,←in_child h hi] at hg
  rw [←twice h.exactCover,h.edges_eq hi]
  exact hg
end

/-! Read a split directly from the two other half-counts. -/

section
variable {w : Ink}

def swing (a b : Nat) := a-b+(b-a)

def gap (L : List (Box d)) (v : Window d) (i : Fin d) :=
  let x := (axis v i).getD 0
  swing (halfAt L (child v i (x+1))) (halfAt L (child v i (x+2)))

theorem turn (x : Ink) : x≠x+1 ∧ x≠x+2 ∧ x+1≠x+2 := by
  exact (by decide +kernel : ∀ a : Fin 3, a≠a+1 ∧ a≠a+2 ∧ a+1≠a+2) x

theorem half_gap {m n u b c : Nat} (h : m+n=2*u) (he : m+2*b=n+2*c) :
    m*n+swing b c^2=u^2 := by
  unfold swing
  rcases Nat.le_total b c with hb|hb
  · have : u=m-(c-b) := by omega
    rw [Nat.sub_eq_zero_of_le hb,Nat.zero_add]
    have hx : n+(c-b)=u := by omega
    have hy : m=u+(c-b) := by omega
    grind
  · rw [Nat.sub_eq_zero_of_le hb,Nat.add_zero]
    have hx : m+(b-c)=u := by omega
    have hy : n=u+(b-c) := by omega
    grind

theorem at_letter (h : Cell L J v) (hi : i∈J) (hx : axis v i=some x)
    (hy : x≠y) (hw : x≠w) (hyw : y≠w) :
    ∃ m n : Nat, m+n=2*halfAt L v ∧ m+2*halfAt L (child v i y)=loadAt L v i ∧
      n+2*halfAt L (child v i w)=loadAt L v i ∧
      crossed (units L v) i=2*m*n := by
  have hp : ∀ b∈units L v, isPair (axis b i)=1 ∧ (axis b i).hit x=1 := by
    intro b hb
    have he : child v i x=v := by
      have := (restored v i x hx).2
      unfold child at this ⊢
      rwa [put_twice] at this
    rw [←he,in_child h hi] at hb
    exact ⟨edge_pair _ _ _ b (List.mem_filter.mp hb).1,
      of_decide_eq_true (List.mem_filter.mp hb).2⟩
  obtain ⟨he,hc⟩ := two_colours hp hy hw hyw
  refine ⟨_,_,?_,labels h hi hx hy,labels h hi hx hw,hc⟩
  rw [←twice h.exactCover]
  exact he

theorem difference (h : Cell L J v) (hi : i∈J) :
    crossed (units L v) i+2*gap L v i^2=2*halfAt L v^2 := by
  obtain ⟨x,hx⟩ := h.letter i hi
  obtain ⟨hy,hw,hyw⟩ := turn x
  obtain ⟨m,n,he,hy,hw,hc⟩ := at_letter h hi hx hy hw hyw
  have ht := half_gap he (hy.trans hw.symm)
  simp only [gap,hx,Option.getD]
  grind
end

end Ternary.Xantus
