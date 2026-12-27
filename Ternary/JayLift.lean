import Ternary.JaySingle

/-! Offer the same sponsor list after a sequence of projections. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


variable {n : Nat} {B : List (Box n)} {f : Fin n → Fin d}
  {r : Box d → Box n} {x : Fin n} {D : List (Box d)}

def Remain (B : List (Box n)) (f : Fin n → Fin d) (i : Fin d) :=
  ∃ j, Solo B j ∧ f j=i

theorem shadow_frame (p : Frame A B f r) {y : Fin n} {b c : Box d}
    (u : Shadow b c (f x) (f y)) : Shadow (r b) (r c) x y := by
  obtain ⟨t,g⟩ := u.1
  refine ⟨⟨t,(p.read _ _).trans g⟩,?_⟩
  intro k hx hy
  rw [p.read,p.read]
  exact u.2 _ (fun z => hx (p.inj z)) (fun z => hy (p.inj z))

theorem sponsors_frame (p : Frame A B f r)
    (u : Sponsors A (Remain B f) (f x) D) : Sponsors B (Solo B) x (D.map r) := by
  intro y hy h
  obtain ⟨v,hv⟩ := u _ ⟨_,hy,rfl⟩ (joint_frame p h)
  refine ⟨v,?_⟩
  rintro b hb g ⟨t,ht⟩
  obtain ⟨a,ha,rfl⟩ := p.member b hb
  obtain ⟨c,hc,q⟩ := hv _ ha ((p.read _ _).symm.trans g) ⟨t,(p.read _ _).symm.trans ht⟩
  exact ⟨r c,List.mem_map.mpr ⟨c,hc,rfl⟩,shadow_frame p q⟩

theorem separate_frame (p : Frame A B f r)
    (u : Separate A (Remain B f) (f x)) : Separate B (Solo B) x := by
  rintro b hb ⟨t,ht⟩ y hy ne ⟨v,hv⟩
  obtain ⟨a,ha,rfl⟩ := p.member b hb
  exact u _ ha ⟨t,(p.read _ _).symm.trans ht⟩ _ ⟨y,hy,rfl⟩ (fun z => ne (p.inj z))
    ⟨v,(p.read _ _).symm.trans hv⟩

theorem singles_frame (p : Frame A B f r) (i : Fin n) :
    singlesAt B i≤singlesAt A (f i) := by
  simpa only [singlesAt,p.read] using p.prices (fun b => Hawfinch.unit (axis b i))

theorem rich_frame (p : Frame A B f r) (h : Rich B x) : Rich A (f x) := by
  constructor
  · obtain ⟨b,hb,v,hv⟩ := h.1
    obtain ⟨a,ha,rfl⟩ := p.member b hb
    exact ⟨a,ha,v,(p.read _ _).symm.trans hv⟩
  intro v
  apply Nat.le_trans (h.2 v)
  simpa only [pop,p.read] using p.prices (fun b => if axis b x=.omitOne v then 1 else 0)

end Ternary.Jay
