import Ternary.OrioleClose

/-! Decomposition trees on actual lists. The index counts affine leaves. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}
variable {q : Nat}

inductive Tree : Ax → Fam → Nat → Prop
  | point {L : Fam} : L.length = 2 → Tree [] L 0
  | triangle {L : Fam} {i : Nat} : L.length = 3 → (∀ t, freq [i] L t = 2) → Tree [i] L 0
  | cycle {I : Ax} {L : Fam} : 3 ≤ I.length → IsCycle I L → Tree I L 0
  | affine {I : Ax} {L : Fam} : IsAffine I L → Tree I L 1
  | idle {I : Ax} {L : Fam} {i : Nat} {b : Z} {q : Nat} : i ∈ I → Constant L i b → Tree (I.erase i) L q → Tree I L q
  | glue {I J K : Ax} {L A B : Fam} {x y : W} {q r : Nat} : Split I L J K A B x y →
      Tree J (y::A) q → Tree K (x::B) r → Tree I L (q+r)

theorem IsCycle.size (r : IsCycle I L) : L.length = 2*I.length := by
  obtain ⟨J,p,c,g,h⟩ := r
  have z := h.length_eq
  rw [List.length_map,Cycle.len_wide,←p.length_eq] at z;exact z

theorem IsAffine.size (r : IsAffine I L) : I.length = 4 ∧ L.length = 9 := by
  obtain ⟨i,j,k,l,rfl,c,g,h⟩ := r
  have z := h.length_eq
  rw [List.length_map] at z
  exact ⟨rfl,z⟩

theorem empty_count (L : Fam) (x : W) : freq [] L x = L.length := by
  simp [freq,hitOn,total_const]

theorem Tree.sound (r : Tree I L q) : Valid I L ∧ 2 ≤ L.length := by
  induction r with
  | point m =>
    refine ⟨?_,by omega⟩
    intro x;right;rw [empty_count,m]
  | triangle m v => exact ⟨fun x => .inr (v x),by omega⟩
  | cycle n w => exact ⟨w.valid,by have := w.size;omega⟩
  | affine w => exact ⟨w.valid,by have := w.size;omega⟩
  | idle hi h _ r => exact ⟨insert_const h hi r.1,r.2⟩
  | glue e _ _ l r =>
    have y := e.words.length_eq
    simp only [List.length_cons,List.length_append] at l r y
    exact ⟨join_valid e l.1 r.1,by omega⟩

theorem one_live (h : Valid [i] L) (g : Live [i] L) : Tree [i] L 0 := by
  have e (w : W) : freq [i] L w = 2 := by
    obtain ⟨b,c,ne,_,_⟩ := twoOthers (w i)
    obtain ⟨v,hv,q⟩ := g i List.mem_cons_self b
    have u : hitOn [i] v w = 1 := by simp [hitOn,q,ne]
    have := inside hv [i] w
    have := h w;omega
  have t := wt_freq [i] (by simp) L
  unfold FiberPair.weight at t
  rw [funext e,constant] at t
  simp only [List.length_cons,List.length_nil] at t
  exact .triangle (by omega) e

end Ternary.Oriole
