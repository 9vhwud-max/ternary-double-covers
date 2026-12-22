import Ternary.KiteHub

/-! A changing axis cannot have all occurrences in any fixed letter. -/
namespace Ternary.NovaChain
open Lower Chart DawnMix CometCore CometInd HaloAxis KiteCore
set_option maxHeartbeats 2100000
variable {d : Nat} {A : List (Box (d+1))}

private theorem drop {α : Type} {L : List α} {f g : α → Nat}
    (p : ∀ a ∈ L, f a ≤ g a) {b : α} (m : b ∈ L) (e : f b < g b) :
    total L f < total L g := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    have l := p a List.mem_cons_self
    have q : ∀ a ∈ L, f a ≤ g a := fun x h => p x (List.mem_cons_of_mem _ h)
    rw [total_cons,total_cons]
    rcases List.mem_cons.mp m with rfl|m
    · have := total_le L f g q;omega
    have := ih q m;omega

private theorem full {α : Type} {L : List α} {f : α → Nat}
    (p : ∀ a ∈ L, f a ≤ 1) (h : L.length ≤ total L f) :
    ∀ a ∈ L, f a = 1 := by
  intro a m
  have := p a m
  by_cases u : f a < 1
  · have g := drop (g:=fun _ => 1) p m u
    rw [total_const,Nat.one_mul] at g;omega
  omega

private theorem letter (s : Side) (v : Fin 3) : s.hit v ≤ 1 := by
  cases s with
  | one j | omitOne j => revert j v;decide

private theorem common (p : Twice A) (i : Fin (d+1)) (v : Fin 3)
    (all : ∀ a ∈ A, (axis a i).hit v = 1)
    (b c : Box (d+1)) (hb : b ∈ A) (hc : c ∈ A) (y : Point d)
    (u : hit (shrink b i) y = 1) (w : hit (shrink c i) y = 1)
    (t : Fin 3) (k : (axis b i).hit t = 1) : (axis c i).hit t = 1 := by
  let f := fun v a => hit a (extendAt y i v)
  have q (a) (m : a ∈ A) : f t a ≤ f v a := by
    simp only [f,Kite.inserted,all a m]
    exact Nat.mul_le_mul_right _ (letter _ _)
  have l : f t b = 1 := by simp [f,Kite.inserted,k,u]
  have m : f v c = 1 := by simp [f,Kite.inserted,all c hc,w]
  by_cases z : f t c < f v c
  · have e := drop q hc z
    have r := member (f t) hb
    change tally A (extendAt y i t) < tally A (extendAt y i v) at e
    change f t b ≤ tally A (extendAt y i t) at r
    have := p (extendAt y i t);have := p (extendAt y i v);omega
  have e : f t c = (axis c i).hit t := by simp [f,Kite.inserted,w]
  have := q c hc;omega

private theorem sideEq (a b : Side) (q : ∀ t, a.hit t=1 ↔ b.hit t=1) : a=b := by
  revert q
  cases a <;> cases b <;> rename_i x y <;> revert x y <;> decide

private theorem tail {b : Box (d+1)} {t : Point (d+1)} (i : Fin (d+1)) (h : hit b t=1) :
    hit (shrink b i) (shrink t i)=1 ∧ (axis b i).hit (axis t i)=1 := by
  rw [Kite.selectAt b t i] at h
  rcases hitBit (shrink b i) (shrink t i) with z|z <;> simp [z] at h ⊢
  exact h

theorem change (p : Twice A) (i : Fin (d+1)) (q : Changes A i) :
    ∀ v, (restrictList A i v).length < A.length := by
  intro v
  apply Nat.lt_of_not_ge;intro e
  have f : (restrictList A i v).length = total A (fun a => (axis a i).hit v) := by
    simpa only [total_const,Nat.one_mul,Nat.mul_one] using restrict_total A i v (fun _ => 1)
  rw [f] at e
  have all := full (fun a _ => letter _ _) e
  obtain ⟨t,b,hb,c,hc,u,w,k⟩ := q
  have s := (tail i u).1;have r := (tail i w).1
  apply k
  exact sideEq _ _ (fun j => ⟨common p i v all b c hb hc _ s r j,
    common p i v all c b hc hb _ r s j⟩)

theorem fewer (i : Fin (d+1)) (q : Changes A i) : total A (HaloAxis.flag i) < A.length := by
  apply Nat.lt_of_not_ge;intro e
  have k (b : Box (d+1)) (_ : b ∈ A) : flag i b ≤ 1 := by
    have := Flare.sizes (axis b i)
    unfold flag;omega
  have all := full k e
  obtain ⟨t,b,hb,c,hc,u,w,n⟩ := q
  have singleton (a : Side) (v : Fin 3) (k : 2-size a = 1) (g : a.hit v=1) :
      a=.one v := by
    revert k g
    cases a with
    | one j | omitOne j => revert j v;decide
  exact n ((singleton _ _ (all b hb) (tail i u).2).trans
    (singleton _ _ (all c hc) (tail i w).2).symm)

end Ternary.NovaChain
