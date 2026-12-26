import Ternary.QuetzalCarrier

/-! A distinct third mark on each side of the shared axis. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

variable {s : Bool} {p : Tile α}

/-- Either a constant, a row, or the crossed triangle supplies the extra mark. -/
theorem Gate.third (q : Gate T a b c d e s p) (h : Data L T)
    (g : Bow T a b c d e) : Third L T a b c d e p := by
  have r := patterns (T b d) (T b e) (T d c) (T c e) s
  dsimp only at r
  rcases r with ⟨B,C,D,E⟩|⟨B,C,D,E⟩|⟨A,C,D,E⟩|⟨A,B,D,E⟩|⟨A,B,C,E⟩|⟨A,B,C,D⟩|⟨y,z⟩
  · refine ⟨_, h.ends s, Ne.symm (dot_ne_end (fan_marks T a b c).dot s),
      Ne.symm (dot_ne_end (fan_marks T a d e).dot s), ?_⟩
    exact Port.hits q (by simp [Free,endpt]) (.inr rfl) (.inr (congrArg some B))
      (.inr (congrArg some C)) (.inr (congrArg some D)) (.inr (congrArg some E))
  · apply q.ray h g (i := a) (.inl rfl) (.inl (ray_self T _))
    · right; rw [ray_at T (h.diff g.first.ab), g.first.ab,B]
    · right; rw [ray_at T (Ne.symm (h.diff g.first.ca)), h.rev g.first.ca,C]
    · right; rw [ray_at T (h.diff g.last.ab), g.last.ab,D]
    · right; rw [ray_at T (Ne.symm (h.diff g.last.ca)), h.rev g.last.ca,E]
  · apply q.ray h g (i := b) (.inr (.inl rfl))
    · right; rw [ray_at T (Ne.symm (h.diff g.first.ab)),h.rev g.first.ab,A]
    · exact .inl (ray_self T _)
    · right; rw [ray_at T (h.diff g.first.bc),g.first.bc,C]
    · right; rw [ray_at T g.bd,D]
    · right; rw [ray_at T g.be,E]
  · apply q.ray h g (i := c) (.inr (.inr (.inl rfl)))
    · right; rw [ray_at T (h.diff g.first.ca),g.first.ca,A]
    · right; rw [ray_at T (Ne.symm (h.diff g.first.bc)),h.rev g.first.bc,B]
    · exact .inl (ray_self T _)
    · right; rw [ray_at T g.cd,h.skew g.cd,D]
    · right; rw [ray_at T g.ce,E]
  · apply q.ray h g (i := d) (.inr (.inr (.inr (.inl rfl))))
    · right; rw [ray_at T (Ne.symm (h.diff g.last.ab)),h.rev g.last.ab,A]
    · right; rw [ray_at T (Ne.symm g.bd),h.skew (Ne.symm g.bd),B]
    · right; rw [ray_at T (Ne.symm g.cd),C]
    · exact .inl (ray_self T _)
    · right; rw [ray_at T (h.diff g.last.bc),g.last.bc,E]
  · apply q.ray h g (i := e) (.inr (.inr (.inr (.inr rfl))))
    · right; rw [ray_at T (h.diff g.last.ca),g.last.ca,A]
    · right; rw [ray_at T (Ne.symm g.be),h.skew (Ne.symm g.be),B]
    · right; rw [ray_at T (Ne.symm g.ce),h.skew (Ne.symm g.ce),C]
    · right; rw [ray_at T (Ne.symm (h.diff g.last.bc)),h.rev g.last.bc,D]
    · exact .inl (ray_self T _)
  · exact q.cross h g y z

theorem Gate.heavy (q : Gate T a b c d e s p) (h : Data L T)
    (g : Bow T a b c d e) : 4 ≤ (sectionAt L p).length := by
  obtain ⟨w,hw,n,m,t⟩ := q.third h g
  obtain ⟨x,y⟩ := q.both h g
  have a1 : fan T a b c ∈ sectionAt L p := mem_section.mpr ⟨h.corner g.first,x⟩
  have a2 : fan T a d e ∈ sectionAt L p := mem_section.mpr ⟨h.corner g.last,y⟩
  have a3 : w ∈ sectionAt L p := mem_section.mpr ⟨hw,t⟩
  have v : ¬ (sectionAt L p).length ≤ 2 := by
    intro le
    rcases pair_list le a1 a2 (h.diff_fans g) with u|u <;> simp [u,n,m] at a3
  have ev := h.even p
  omega

end Ternary.Quetzal
