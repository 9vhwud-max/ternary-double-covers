import Ternary.OwletTight

/-! Tradeoff and rigidity for the original mixed equation. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

variable {A M : List (Box d)}

theorem puncture (h : DawnMix.Mixed A (dot r :: M))
    (e : ∀ a ∈ A, Root.agreement r a = 0) (f : ∀ b ∈ M, Root.agreement r b = 0) :
    Punctured (tag A M) r := by
  constructor
  · intro x
    have y := tag_covers h x
    rw [zsum_cons]
    simp only [tag,List.map_cons,zsum,List.map_append,List.sum_append,List.sum_cons] at y ⊢
    simp only [tip] at *
    omega
  intro z u
  simp only [tag,List.mem_append,List.mem_map] at u
  rcases u with ⟨a,w,rfl⟩|⟨b,w,rfl⟩
  · exact e a w
  exact f b w

theorem tag_ord (A M : List (Box d)) : ord (tag A M) = A.length := by
  rw [ord,tag,Lapwing.join_sum,Lapwing.map_sum,Lapwing.map_sum]
  simp [total_const]

theorem tradeoff (k : 2 ≤ d) (h : DawnMix.Mixed A (dot r :: M))
    (e : ∀ a ∈ A, Root.agreement r a = 0) (f : ∀ b ∈ M, Root.agreement r b = 0) :
    2^d + 1 ≤ A.length + (dot r :: M).length ∧
    A.length ≤ 2*d + d*(A.length+M.length-2^d) := by
  have t := puncture h e f
  have x := (sharpen k t).1
  have y := allowance k t
  rw [tag_len] at x
  rw [tag_ord,tag_len] at y
  exact ⟨by rw [List.length_cons];omega,y⟩

theorem equality (k : 2 ≤ d) (h : DawnMix.Mixed A (dot r :: M))
    (e : ∀ a ∈ A, Root.agreement r a = 0) (f : ∀ b ∈ M, Root.agreement r b = 0)
    (p : 0 < A.length) (w : A.length+M.length = 2^d) :
    A.length = 2*d ∧
      ∀ a ∈ A, ∃ i, axis a i = .omitOne (axis r i) ∧
        ∀ j, j ≠ i → isPair (axis a j) = 1 ∧ (axis a j).hit (axis r j) = 1 := by
  have t := puncture h e f
  have b : (tag A M).length = 2^d := by rw [tag_len,w]
  have u := tight k t b
  rw [tag_ord] at u
  refine ⟨by omega,?_⟩
  intro a z
  have y : (a,false) ∈ tag A M := by simp [tag,z]
  exact tight_ordinary k t b y rfl

end Ternary.Owlet
