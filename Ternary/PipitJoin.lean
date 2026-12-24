import Ternary.PipitShell

/-! An optimal partition into three families. The number of affine leaves is intrinsic. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

theorem cross (e : Split I L J K A B x y) (d : I.Nodup) {q r : Nat}
    (l : Realized J (y::A) q) (u : Realized K (x::B) r) : Realized I L (q+r) := by
  obtain ⟨P,h,p⟩ := l
  obtain ⟨Q,g,w⟩ := u
  obtain ⟨X,a,xv⟩ := shell (e.nodup d).2.1 x
  obtain ⟨Y,b,yv⟩ := shell (e.nodup d).1 y
  let M := prod J Y X ++ prod J P [pairBox x] ++ prod J [pairBox y] Q
  refine ⟨M,?_,?_⟩
  · intro t
    have f {H : Ax} : Agree H t t := fun _ _ => rfl
    have eq : freq I L t = freq I A t + freq I B t := by
      unfold freq;rw [total_perm e.words];simp [total]
    have o : hitOn J y t + freq J A t + 2*visits J P t = 2 := h t
    have z : hitOn K x t + freq K B t + 2*visits K Q t = 2 := g t
    unfold M
    rw [eq,fixed_sum e.axes f f e.left,fixed_sum e.flip.axes f f e.right,
      visits_append,visits_append,visits_prod d e.axes,visits_prod d e.axes,
      visits_prod d e.axes,visits_pair,visits_pair]
    have v := xv t;have k := yv t
    rcases hit_bit K x t with m|m <;> rcases hit_bit J y t with n|n <;> grind
  · have z := e.words.length_eq
    have v : 2^I.length = 2^J.length * 2^K.length := by
      rw [e.axes.length_eq,List.length_append,Nat.pow_add]
    simp only [M,List.length_append,prod_len,List.length_cons,List.length_nil] at p w z ⊢
    rw [v,←a,←b]
    grind

theorem realize_tree {q : Nat} (r : Tree I L q) (d : I.Nodup) : Realized I L q := by
  induction r with
  | point m => exact empty_bound m
  | triangle m v => exact triangle_bound m v
  | cycle n r => exact cycle_bound r n d
  | affine r => exact affine_bound r d
  | idle hi e _ ih => exact extend d hi e (ih (d.erase _))
  | glue e _ _ l u => exact cross e d (l (e.nodup d).1) (u (e.nodup d).2.1)

theorem intrinsic {q r : Nat} (s : Tree I L q) (t : Tree I L r) (d : I.Nodup) :
    q = r := by
  obtain ⟨M,h,m⟩ := realize_tree s d
  obtain ⟨N,g,n⟩ := realize_tree t d
  have := lower s d g
  have := lower t d h
  omega

end Ternary.Pipit
