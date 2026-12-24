import Ternary.TiliaAttain

/-! Each constructed triple is attained by a list of actual boxes. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Elm Wall Cycle CometCore

variable {d m t : Nat}

theorem pure_front (c : Fin 3) {G : List (Box d)} (h : Pure G) :
    Pure (front (.omitOne c) G) := by
  intro b hb
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  exact h v hv

theorem pure_solid (c : Fin 3) (d : Nat) : Pure (solid (.omitOne c) d) := by
  induction d with
  | zero => intro b _;trivial
  | succ _ ih => exact pure_front c ih

theorem pure_single (b : Bool) (d : Nat) : Pure (Cycle.single true b d) := by
  induction d with
  | zero => intro x h;contradiction
  | succ d ih =>
    intro x h
    rcases List.mem_append.mp h with v|v
    · exact pure_front (digit (!b)) ih _ v
    · exact pure_front 2 (pure_solid (digit (!(!b))) d) _ v

theorem pure_wide (d : Nat) : Pure (wide d) := by
  intro b hb
  rcases List.mem_append.mp hb with v|v
  · exact pure_single false d _ v
  · exact pure_single true d _ v

theorem attained_point : Attained 0 2 0 := by
  refine ⟨[(),()],?_,?_,rfl,rfl⟩
  · intro b _;trivial
  · intro t;right;rfl

theorem attained_unused : Attained 1 2 0 := by
  refine ⟨[(.omitOne 0,()),(.omitOne 0,())],?_,?_,rfl,by decide +kernel⟩
  · intro b h
    repeat' (first | exact True.intro | exact False.elim (List.not_mem_nil h) | rcases List.mem_cons.mp h with rfl|h)
  · rintro ⟨v,⟨⟩⟩;revert v;decide +kernel

theorem attained_triangle : Attained 1 3 1 := by
  refine ⟨[(.omitOne 0,()),(.omitOne 1,()),(.omitOne 2,())],?_,?_,rfl,by decide +kernel⟩
  · intro b h
    repeat' (first | exact True.intro | exact False.elim (List.not_mem_nil h) | rcases List.mem_cons.mp h with rfl|h)
  · rintro ⟨v,⟨⟩⟩;revert v;decide +kernel

theorem attained_affine : Attained 4 9 72 := by
  obtain ⟨G,p,h,l,b⟩ := Elm.amplify 1
  exact ⟨G,p,h,l,by rw [b]⟩

theorem Atlas.realize (r : Atlas d m t) : Attained d m t := by
  induction r with
  | point => exact attained_point
  | triangle => exact attained_triangle
  | affine => exact attained_affine
  | @normal d t n e =>
    refine ⟨wide d,pure_wide d,Dawn.twiceWide d,len_wide d,?_⟩
    have := Dawn.billWide d
    rw [Nat.mul_assoc] at this ⊢
    omega
  | idle r ih => simpa using ih.join attained_unused r.min (by decide)
  | join _ _ x y ih ig => exact ih.join ig x.min y.min

theorem exact_spectrum : Atlas d m t ↔ 0 < m ∧ Attained d m t := by
  refine ⟨fun r => ⟨Nat.lt_of_succ_le (Nat.le_trans (by decide) r.min),r.realize⟩,?_⟩
  rintro ⟨ne,G,p,h,l,b⟩
  have v := valid_list p h
  have q := spectrum v (axes_nodup d) (by rw [List.length_map,l];exact ne)
  have e := count p h
  rw [supportLines_eq v (axes_nodup d),l,Nat.mul_comm] at e
  rw [axes_len,List.length_map,l] at q
  have u : full (axes d) (G.map omitted) = t := by rw [Nat.mul_comm m] at b;omega
  rw [u] at q
  exact q

end Ternary.Tilia
