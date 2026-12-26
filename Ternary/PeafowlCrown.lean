import Ternary.PeafowlTop

/-! An extreme ray or parity triangle for every finite subalphabet. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type} {S : Tile α → Prop} {T : α → α → Bool}
variable {a b c d e i j k l : α} {u v w : Tile α}

variable {L : List α}

theorem thin_list (p : α → Bool) (ha : a ∈ L) (h : p a = false) :
    (L.filter p).length < L.length := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [List.filter_cons, List.length_cons]
    by_cases v : p b = true
    · have g : a ∈ L := by
        rcases List.mem_cons.mp ha with r|r
        · rw [r, v] at h; contradiction
        · exact r
      simp [v, ih g]
    · simp [v]
      exact Nat.lt_succ_of_le (List.length_filter_le p L)

theorem Rows.over (R : Rows S T) (f : Tri T a b c)
    (q : Crown T (L.filter fun i => decide (Upper T a b c i))) : Crown T L := by
  let M := L.filter fun i => decide (Upper T a b c i)
  have onM (i : α) : i ∈ M ↔ i ∈ L ∧ Upper T a b c i := by simp [M]
  rcases q with ⟨x,hx,p⟩|⟨x,y,z,t,hx,hy,hz,p⟩
  · obtain ⟨u, d⟩ := (onM x).mp hx
    refine .inl ⟨x,u,?_⟩
    intro i hi ne
    by_cases v : Upper T a b c i
    · exact p i ((onM i).mpr ⟨hi,v⟩) ne
    · exact d.wall f R v
  · obtain ⟨u,d⟩ := (onM x).mp hx
    obtain ⟨v,e⟩ := (onM y).mp hy
    obtain ⟨w,g⟩ := (onM z).mp hz
    refine .inr ⟨x,y,z,t,u,v,w,?_⟩
    intro i hi ix iy iz
    by_cases n : Upper T a b c i
    · exact p i ((onM i).mpr ⟨hi,n⟩) ix iy iz
    · rw [d.wall f R n,e.wall f R n,g.wall f R n]
      rfl

theorem Rows.crown (R : Rows S T) (L : List α) (nonempty : L ≠ []) : Crown T L := by
  by_cases g : ∃ a b c, a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ Tri T a b c
  · obtain ⟨a,b,c,ha,hb,hc,f⟩ := g
    by_cases h : ∃ i ∈ L, Upper T a b c i
    · obtain ⟨i,hi,u⟩ := h
      let M := L.filter fun i => decide (Upper T a b c i)
      have hm : i ∈ M := by simp [M,hi,u]
      have small : M.length < L.length := thin_list _ ha (by simp [Upper,R.diag])
      have ne : M ≠ [] := by intro e; simp [e] at hm
      exact R.over f (Rows.crown R M ne)
    · exact R.top f ha hb hc (fun i hi u => h ⟨i,hi,u⟩)
  · have t : Clear T L := fun a b c ha hb hc f => g ⟨a,b,c,ha,hb,hc,f⟩
    exact .inl (t.extreme R nonempty true)
termination_by L.length
decreasing_by exact small

end Ternary.Peafowl
