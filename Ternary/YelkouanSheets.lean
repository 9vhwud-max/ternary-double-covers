import Ternary.XantusSample

namespace Ternary.Yelkouan
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
open Jacana
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}

/-! A debit requires a light neighbour in both directions. -/

section
variable {p : Map2} {F : Map3}

def litLine (f : Ink → Nat) := if f 0=1 ∨ f 1=1 ∨ f 2=1 then 1 else 0

theorem lit_iff {f : Ink → Nat} : litLine f=1 ↔ ∃ x, f x=1 := by
  constructor
  · unfold litLine; split
    · rename_i he
      intro _
      rcases he with h|h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      exact ⟨2,h⟩
    intro hz; omega
  rintro ⟨x,h⟩
  rcases (by decide +kernel : ∀ x : Fin 3, x=0 ∨ x=1 ∨ x=2) x with rfl|rfl|rfl <;> simp [litLine,h]

def Reduced (p : Map2) : Prop :=
  ∀ a b, 2≤p a b → litLine (fun x => p x b)=1 ∧ litLine (p a)=1

theorem by_corner (h : Corner p x y) : Reduced p := by
  intro a b he
  have ha : a≠x := by
    intro e; subst a
    by_cases q : b=y
    · subst b; have := h.zero; omega
    have := h.row b q; omega
  have hb : b≠y := by intro e; subst b; have := h.col a ha; omega
  exact ⟨lit_iff.mpr ⟨x,h.row b hb⟩,lit_iff.mpr ⟨y,h.col a ha⟩⟩

theorem by_cross (h : Frame p) (e : 0<area (Gallinule.cross p)) : Reduced p := by
  obtain ⟨x,y,he⟩ := sample2 e
  have hf : horiz p x=3 ∧ vert p y=3 := by
    unfold Gallinule.cross at he; split at he <;> first | assumption | omega
  intro a b _
  exact ⟨lit_iff.mpr ⟨x,exact_row h hf.1 b⟩,lit_iff.mpr ⟨y,exact_col h hf.2 a⟩⟩

def price (p : Map2) : Map2 := fun a b =>
  big (p a b) * tariff (idle (vert p b) * litLine (fun x => p x b))
    (idle (horiz p a) * litLine (p a))

theorem same_price (h : Reduced p) : price p=deposit p := by
  funext a b
  by_cases he : 2≤p a b
  · obtain ⟨hx,hy⟩ := h a b he
    simp only [price,hx,hy,Nat.mul_one,deposit]
  simp [price,deposit,big,he]

theorem pay_page (h : Frame p) : spent p≤area (price p) := by
  by_cases he : 0<area (Gallinule.cross p)
  · rw [same_price (by_cross h he)]
    exact total_charge h
  have hd : area (Gallinule.debit p)≤area (Gallinule.cross p) := by
    apply grid_le; intro a b; unfold Gallinule.debit; split <;> omega
  have hg : area (extraDebit p)≤area (Gallinule.debit p) := by
    apply grid_le; intro a b; unfold extraDebit; split <;> omega
  unfold Jacana.spent; omega

theorem pooled (s : Stack F) :
    4*countForks F+sum3 (fun t => spent (pageZ F t))≤
    sum3 (fun t => area (price (pageZ F t))) := by
  by_cases hn : 0<countForks F
  · obtain ⟨x,y,h⟩ := fork_present hn
    have he (t) := same_price (by_corner (h t))
    simp only [he]
    exact combination s
  have he : countForks F=0 := by omega
  rw [he,Nat.mul_zero,Nat.zero_add]
  exact ternary_le (fun a => pay_page (s.top a))
end

/-! Lift the restricted price from the three pages. -/

section
def eligible (L : List (Box d)) (v : Window d) (i : Fin d) :=
  off L v i * litLine (fun a => halfAt L (child v i a))

def payment (L : List (Box d)) (v : Window d) (i j : Fin d) :=
  storm L v*tariff (eligible L v i) (eligible L v j)

theorem resample (ij : i≠j) (L : List (Box d)) (v : Window d) (a b : Ink) :
    (fun x => halfAt L (child (child (child v j b) i a) i x)) =
        (fun x => slab L v i j x b) ∧
    (fun x => halfAt L (child (child (child v j b) i a) j x)) =
        slab L v i j a := by
  constructor
  · funext x
    change halfAt L _=halfAt L (child (child v j b) i x)
    unfold child; rw [put_twice]
  funext x
  rw [children ij.symm (v:=v)]
  change halfAt L _=halfAt L (child (child v j x) i a)
  rw [children ij.symm]
  unfold child; rw [put_twice]

theorem sheet_payment (h : Cell L J v) (hi : i∈J) (hj : j∈J) (ij : i≠j) :
    sheet i j (fun w => payment L w i j) v=price (slab L v i j) := by
  funext a b
  have p := (h.move hj b).move hi a
  rw [sheet,payment,eligible,eligible,(resample ij L v a b).1,(resample ij L v a b).2,storm_big h.exactCover,off,off,p.parity hi,p.parity hj,
    (sheet_load ij _ _ a b).1,(sheet_load ij _ _ a b).2]
  rfl

theorem page_payment (h : Cell L J v) (hi : i∈J) (hj : j∈J) (ij : i≠j) :
    area (sheet i j (fun w => charge L w i j) v)≤
      area (sheet i j (fun w => payment L w i j) v) := by
  rw [sheet_charge ij,sheet_payment h hi hj ij]
  exact pay_page (cell_frame h hi hj ij)

theorem three_payment (h : Cell L J v) (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    4*sumOn i j k (fun w => prongs L w i j k) v+
    3*sumOn i j k (fun w => charge L w i j) v≤
      3*sumOn i j k (fun w => payment L w i j) v := by
  have a : sumOn i j k (fun w => prongs L w i j k) v=3*countForks (half L v i j k) :=
    (marking_tile v ij ik jk).directions L
  have b : sumOn i j k (fun w => charge L w i j) v=
      sum3 (fun c => spent (pageZ (half L v i j k) c)) := by
    unfold sumOn volume3
    apply congrArg sum3
    funext c
    exact sheet_charge ij (child v k c) L
  have c : sumOn i j k (fun w => payment L w i j) v=sum3 (fun t => area (price (pageZ (half L v i j k) t))) := by
    unfold sumOn volume3
    apply congrArg sum3
    funext t
    exact congrArg area (sheet_payment (h.move hk t) hi hj ij)
  rw [a,b,c,Nat.mul_left_comm 4 3,←Nat.mul_add]
  exact Nat.mul_le_mul_left 3 (pooled (h.real hi hj hk ij ik jk).stack)
end

end Ternary.Yelkouan
