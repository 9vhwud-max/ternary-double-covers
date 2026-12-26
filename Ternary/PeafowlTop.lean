import Ternary.PeafowlUpper

/-! The extreme member of a nontrivial belt. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type} {S : Tile α → Prop} {T : α → α → Bool}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- At least one of the forced words covers the all-false corner on L. -/
def Crown (T : α → α → Bool) (L : List α) : Prop :=
  (∃ a ∈ L, ∀ i ∈ L, a ≠ i → T a i = true) ∨
  ∃ a b c, Tri T a b c ∧ a ∈ L ∧ b ∈ L ∧ c ∈ L ∧
    ∀ i ∈ L, i ≠ a → i ≠ b → i ≠ c → vote (T a i) (T b i) (T c i) = true

variable {L : List α}

theorem Rows.wide (R : Rows S T) (f : Tri T a b c) (g : Tri T a b d)
    (cd : c ≠ d) (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (top : ∀ i ∈ L, ¬ Upper T a b c i) : Crown T L := by
  let M := L.filter fun i => decide (Belt T a b i)
  have onM (i : α) : i ∈ M ↔ i ∈ L ∧ Belt T a b i := by simp [M]
  have mc := (onM c).mpr ⟨hc,f.bc,f.ca⟩
  have hg := belt_clear R f.ab (L := M) (fun _ h => ((onM _).mp h).2)
  obtain ⟨k,hk,p⟩ := hg.extreme R (by intro e; simp [e] at mc) false
  obtain ⟨mk,x,y⟩ := (onM k).mp hk
  have t : Tri T a b k := ⟨f.ab,x,y⟩
  obtain ⟨j,r,ne⟩ : ∃ j, Tri T a b j ∧ k ≠ j := by
    by_cases z : k = c
    · exact ⟨d, g, by rw [z]; exact cd⟩
    · exact ⟨c,f,z⟩
  refine .inr ⟨a,b,k,t,ha,hb,mk,?_⟩
  intro i hi ia ib ik
  by_cases u : Belt T a b i
  · rw [R.switch u.2, u.1, p i ((onM i).mpr ⟨hi,u⟩) (Ne.symm ik)]
    rfl
  obtain ⟨ac,bc⟩ := belt_uniform R f g cd ia ib u
  obtain ⟨ak,_⟩ := belt_uniform R t r ne ia ib u
  have aw : T a i = true := by
    cases v : T a i with
    | true => rfl
    | false =>
      have ic : i ≠ c := by rintro rfl; exact u ⟨f.bc,f.ca⟩
      exact False.elim (top i hi ⟨R.flip (Ne.symm ia) v,
        R.flip (Ne.symm ib) (bc.trans (ac.symm.trans v)),
        R.flip (Ne.symm ic) (ac.symm.trans v)⟩)
  rw [← ak, bc, ← ac, aw]
  rfl

theorem extra (x y z : Bool) (notTop : ¬(x = false ∧ y = false ∧ z = false))
    (loss : vote x y z = false) :
    (x = false ∧ y = true) ∨ (y = false ∧ z = true) ∨ (z = false ∧ x = true) := by
  revert x y z
  decide

theorem Rows.top (R : Rows S T) (f : Tri T a b c)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (top : ∀ i ∈ L, ¬ Upper T a b c i) : Crown T L := by
  by_cases bad : ∃ i ∈ L, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ vote (T a i) (T b i) (T c i) = false
  · obtain ⟨i,hi,ia,ib,ic,e⟩ := bad
    have v : ¬(T a i = false ∧ T b i = false ∧ T c i = false) := by
      rintro ⟨x,y,z⟩
      exact top i hi ⟨R.flip (Ne.symm ia) x,R.flip (Ne.symm ib) y,R.flip (Ne.symm ic) z⟩
    rcases extra _ _ _ v e with ⟨x,y⟩|⟨y,z⟩|⟨z,x⟩
    · exact R.wide f ⟨f.ab,y,R.flip (Ne.symm ia) x⟩ (Ne.symm ic) ha hb hc top
    · exact R.wide f.turn ⟨f.bc,z,R.flip (Ne.symm ib) y⟩ (Ne.symm ia) hb hc ha
        (fun j hj q => top j hj q.turn.turn)
    · exact R.wide f.turn.turn ⟨f.ca,x,R.flip (Ne.symm ic) z⟩ (Ne.symm ib) hc ha hb
        (fun j hj q => top j hj q.turn)
  · refine .inr ⟨a,b,c,f,ha,hb,hc,?_⟩
    intro i hi u v w
    cases e : vote (T a i) (T b i) (T c i)
    · exact False.elim (bad ⟨i,hi,u,v,w,e⟩)
    · rfl

end Ternary.Peafowl
