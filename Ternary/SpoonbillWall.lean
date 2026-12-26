import Ternary.SpoonbillSingle

/-! The vertices above a triangle and the cut they would induce. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

theorem Good.along (q : Good D T J) (f : Round T J a b c) (hi : J i = true)
    (ib : i ≠ b) (ic : i ≠ c) (v : T i a = true) : T i b = true := by
  cases g : T i b with
  | true => rfl
  | false =>
    have u : Round T J a b i :=
      ⟨⟨f.ab,flip q.table ib g,v⟩,f.left,f.mid,hi⟩
    exact False.elim (ic (q.single u f))

theorem Good.wall (q : Good D T J) (r : Round T J a b c) (hi : J i = true)
    (hj : J j = true) (u : Upper T a b c i) (g : T j a = false) : T i j = true := by
  by_cases ja : j = a
  · exact ja.symm ▸ u.1
  by_cases jb : j = b
  · exact jb.symm ▸ u.2.1
  by_cases jc : j = c
  · exact jc.symm ▸ u.2.2
  cases z : T i j with
  | true => rfl
  | false =>
    have ij : i ≠ j := by
      intro eq
      have p := u.1
      rw [eq,g] at p; contradiction
    have h : Bow T a b c j i := ⟨r.toTri,
      ⟨flip q.table ja g,flip q.table ij z,u.1⟩, Ne.symm jb,
      Ne.symm (apart q.table u.2.1), Ne.symm jc, Ne.symm (apart q.table u.2.2)⟩
    exact False.elim (q.safe r.left r.mid r.right hj hi h)

theorem Good.below (q : Good D T J) (f : Round T J a b c) (hi : J i = true)
    (ia : i ≠ a) (ib : i ≠ b) (ic : i ≠ c) : T a i = true := by
  cases g : T a i with
  | true => rfl
  | false =>
    have x := flip q.table (Ne.symm ia) g
    have y := q.along f hi ib ic x
    have z := q.along f.turn hi ic ia y
    have u : Upper T a b c i := ⟨x,y,z⟩
    have p : Upper T a b c a := by
      apply whole q.table q.kept (Upper T a b c) hi u _ a f.left
      intro j k hj hk v n
      cases w : T k a
      · exact q.wall f hj hk v w
      cases s : T k b
      · exact q.wall f.turn hj hk v.turn s
      cases t : T k c
      · exact q.wall f.turn.turn hj hk v.turn.turn t
      exact False.elim (n ⟨w,s,t⟩)
    have bad := p.1
    simp [q.table.diag] at bad

theorem Good.only (q : Good D T J) (f : Round T J a b c) :
    ∀ i, J i = true → On a b c i := by
  apply whole q.table q.kept (On a b c) f.left (.inl rfl)
  intro i j _ hj hi n
  have x : j ≠ a := fun e => n (.inl e)
  have y : j ≠ b := fun e => n (.inr (.inl e))
  have z : j ≠ c := fun e => n (.inr (.inr e))
  rcases hi with rfl|rfl|rfl
  · exact q.below f hj x y z
  · exact q.below f.turn hj y z x
  · exact q.below f.turn.turn hj z x y

end Ternary.Spoonbill
