import Ternary.VioletcapAdvance

/-! All records on one ordered pair identify the same empty line. -/
namespace Ternary.Violetcap
open Lower Chart
set_option maxHeartbeats 5740000
set_option maxRecDepth 5746

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck

theorem carry_letter (h : b ∈ units L z) (p : isPair (axis b i) = 1)
    {x : Ink} (hx : omission (axis b i) ≠ x) :
    b ∈ units L (child z i x) := by
  obtain ⟨hb,hv⟩ := List.mem_filter.mp h
  have he := of_decide_eq_true hv
  have f : ∀ S : Side, ∀ y : Ink, isPair S=1 → omission S ≠ y →
      overlap (some y) S = 1 := by
    intro S; cases S with
    | one z => intro y hy; contradiction
    | omitOne z => revert z; decide
  obtain ⟨_,hn,hw⟩ := factor z b i
  rw [vol_compatible he i,he,Nat.one_mul] at hn
  apply recorded hb
  rw [child,hw,f _ x p hx,Nat.one_mul,←hn]

theorem vacuum (h : countAt L z = 0) (hb : b ∈ units L z) : False := by
  have e := List.length_pos_of_mem hb
  unfold countAt at h
  omega

theorem clean_pair (h : Clean L I z i) (hm : i∈I)
    (hv : shares I z v) (hb : b ∈ units L v) : isPair (axis b i)=1 :=
  all_pair L I z v hv b hb i ((core_iff ..).mpr ⟨hm,h⟩)

variable {a u : Ink}

theorem Pin.missing (p : Pin L z i j k a) (hb : b ∈ units L z) :
    omission (axis b i)=a := by
  apply Classical.byContradiction; intro g
  have h := clean_pair (p.firm.1 i (by simp)) (by simp) (same _ _) hb
  obtain ⟨x,hx⟩ := p.hj
  obtain ⟨r,hr⟩ := letter (tick_live p.ask)
  have f := p.edge x r
  rw [ite_eq_left hr] at f
  have equ : tile z i j k a x r = child z i a := by
    simp only [tile,child,←hr,←hx,put_back]
  rw [equ] at f
  exact vacuum f (carry_letter hb h g)

theorem agree (p : Pin L z i j k a) (q : Pin L z i j l u) : a=u := by
  obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos
    (show 0 < (units L z).length by change 0 < countAt L z; rw [p.hit]; decide)
  exact (p.missing hb).symm.trans (q.missing hb)

end Ternary.Violetcap
