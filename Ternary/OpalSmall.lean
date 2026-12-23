import Ternary.OpalMergeBase

/-! Compressing a small fixed-letter slice when at most one of the
two possible participating pair sides occurs. -/
namespace Ternary.OpalSmall
open Lower Chart DawnMix CometCore
set_option maxHeartbeats 2000000
variable {d : Nat} {A M : List (Box (d+1))}

private theorem residual (r t : Side) (v : Fin 3)
    (x : r.hit v=1) (y : t.hit v=1) (g : r=.one v ∨ t=.one v) :
    (∀ j, r.hit j + t.hit j = 2*(Side.one v).hit j) ∨
      ∃ u, ∀ j, r.hit j + t.hit j = 2*(Side.one v).hit j + (Side.one u).hit j := by
  cases r with | one p | omitOne p => cases t with
  | one q | omitOne q => revert p q v; decide

private theorem reduce (h : Mixed A M) (s : A.length=15)
    (bad : A.length+M.length < 2^(d+1)) (i : Fin (d+1)) (v : Fin 3)
    (R P : List (Box (d+1))) (z : Box d) (r t : Side)
    (x : r.hit v=1) (y : t.hit v=1) (g : r=.one v ∨ t=.one v)
    (n : R.length+P.length+2 ≤ A.length)
    (p : ∀ u, tally A u = tally R u + 2*tally P u +
      (r.hit (axis u i) + t.hit (axis u i))*hit z (shrink u i)) : False := by
  let c := extendAt z i (.one v)
  rcases residual r t v x y g with f|⟨j,f⟩
  · have m : Mixed R (c::(P++M)) := by
      intro u
      have a := h u
      rw [p,f,Nat.mul_assoc] at a
      change tally R u + 2*(hit c u+tally (P++M) u) = 2
      unfold c
      rw [OpalMerge.joinBox,Cycle.count_join]
      omega
    have := Nova.throughFourteen _ _ _ m (by omega)
    simp only [List.length_cons,List.length_append] at this;omega
  let b := extendAt z i (.one j)
  have m : Mixed (b::R) (c::(P++M)) := by
    intro u
    have a := h u
    rw [p,f,Nat.add_mul,Nat.mul_assoc] at a
    change hit b u + tally R u + 2*(hit c u+tally (P++M) u) = 2
    unfold b c
    rw [OpalMerge.joinBox,OpalMerge.joinBox,Cycle.count_join]
    omega
  have := Nova.throughFourteen _ _ _ m (by simp only [List.length_cons];omega)
  simp only [List.length_cons,List.length_append] at this;omega

private theorem parity (a b c : Nat) (x : a=0 ∨ a=1) (y : b=0 ∨ b=1)
    (z : c=0 ∨ c=1) (p : (a+b+c)%2=0) : a+b=c+2*(a*b) := by
  rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> omega

private theorem triple (h : Mixed A M) (s : A.length=15)
    (bad : A.length+M.length < 2^(d+1)) (i : Fin (d+1)) (v : Fin 3)
    (R : List (Box (d+1))) (a b c : Box (d+1)) (n : R.length+3=A.length)
    (f : ∀ u, tally A u = tally R u + (hit a u + hit b u + hit c u))
    (p : ∀ y, (hit (shrink a i) y + hit (shrink b i) y + hit (shrink c i) y)%2=0)
    (x : (axis a i).hit v=1) (y : (axis c i).hit v=1)
    (g : axis a i=.one v ∨ axis b i=.one v ∨ axis c i=.one v)
    (r : axis a i=axis b i) : False := by
  obtain ⟨P,l,k⟩ := OpalMerge.meet a b
  refine reduce h s bad i v R P (shrink c i) (axis a i) (axis c i) x y
    (by rw [←r] at g;rcases g with j|j|j <;> simp [j]) (by omega) ?_
  intro u
  rw [f,k,Kite.selectAt a u i,Kite.selectAt b u i,Kite.selectAt c u i,←r]
  have j := parity _ _ _ (hitBit _ _) (hitBit _ _) (hitBit _ _) (p (shrink u i))
  have z : (axis a i).hit (axis u i) = 0 ∨ (axis a i).hit (axis u i) = 1 := by
    cases axis a i <;> simp only [Side.hit] <;> split <;> omega
  rcases z with e|e <;> rw [e] <;>
    simp only [Nat.add_mul,Nat.zero_mul,Nat.one_mul] <;> omega

theorem exclude (h : Mixed A M) (s : A.length=15)
    (bad : A.length+M.length < 2^(d+1)) (i : Fin (d+1)) (v w : Fin 3)
    (e : ∀ b ∈ A, axis b i = .one v ∨ axis b i = .omitOne w ∨ (axis b i).hit v = 0)
    (a : 0 < KiteCore.amount A i v) (m : (restrictList A i v).length ≤ 3) : False := by
  let f := fun b : Box (d+1) => decide ((axis b i).hit v=1)
  let B := A.filter f
  let R := A.filter (fun b => !f b)
  have g : ∃ b ∈ B, axis b i=.one v := by
    obtain ⟨u,j⟩ := List.exists_mem_of_length_pos a
    obtain ⟨b,k,rfl⟩ := List.mem_map.mp j
    obtain ⟨q,z⟩ := List.mem_filter.mp k
    have l : axis b i=.one v := of_decide_eq_true z
    exact ⟨b,List.mem_filter.mpr ⟨q,by simp [f,l,Side.hit]⟩,l⟩
  have r (b) (k : b ∈ B) : (axis b i).hit v=1 := of_decide_eq_true (List.mem_filter.mp k).2
  have l (b) (k : b ∈ B) : axis b i=.one v ∨ axis b i=.omitOne w := by
    rcases e b (List.mem_filter.mp k).1 with j|j|j
    · exact .inl j
    · exact .inr j
    · have := r _ k;omega
  have perm : A.Perm (B++R) := (List.filter_append_perm f A).symm
  have n : B.length+R.length=A.length := by rw [perm.length_eq,List.length_append]
  have q (u) : tally A u=tally B u+tally R u := by rw [KiteCore.tallyPerm perm,Cycle.count_join]
  have t : restrictList A i v=B.map (fun b => shrink b i) := rfl
  have p := LimeProfile.fixed (A:=A) (fun u => by have := h u;omega) i v
  have k := Mint.noUnit p
  rw [t,List.length_map] at m k
  rw [t] at p
  have pos : 0 < B.length := List.length_pos_of_mem g.choose_spec.1
  have bnd : B.length=2 ∨ B.length=3 := by omega
  clear perm k m pos
  generalize B=C at n q p g r l bnd
  match C with
  | [] | [_] | _::_::_::_::_ => simp at bnd
  | [a,b] =>
    simp only [List.length_cons,List.length_nil] at n
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    have one : axis a i=.one v ∨ axis b i=.one v := by
      obtain ⟨c,ca|ca,k⟩ := g <;> subst c <;> simp [k]
    refine reduce h s bad i v R [] (shrink b i) (axis a i) (axis b i)
      (r a (by simp)) (r b (by simp)) one (by simp;omega) ?_
    intro u
    have z : hit (shrink a i) (shrink u i)=hit (shrink b i) (shrink u i) := by
      have j := p (shrink u i);simp [tally] at j
      have := hitBit (shrink a i) (shrink u i);have := hitBit (shrink b i) (shrink u i)
      omega
    rw [q]
    change hit a u+(hit b u+0)+tally R u=tally R u+2*0+_
    rw [Kite.selectAt a u i,Kite.selectAt b u i,z,Nat.add_mul]
    omega
  | [a,b,c] =>
    simp only [List.length_cons,List.length_nil] at n
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    have one : axis a i=.one v ∨ axis b i=.one v ∨ axis c i=.one v := by
      obtain ⟨u,k|k|k,j⟩ := g <;> subst u <;> simp [j]
    have pair : axis a i=axis b i ∨ axis b i=axis c i ∨ axis c i=axis a i := by
      rcases l a (by simp) with z|z <;> rcases l b (by simp) with y|y <;>
        rcases l c (by simp) with x|x <;> simp [x,y,z]
    simp [tally] at p
    have u (t) : tally A t=tally R t+(hit a t+hit b t+hit c t) := by
      rw [q];simp [tally];omega
    rcases pair with x|x|x
    · exact triple h s bad i v R a b c (by omega) u (fun t => by have := p t;omega)
        (r _ (by simp)) (r _ (by simp)) one x
    · exact triple h s bad i v R b c a (by omega) (fun t => by rw [u];omega)
        (fun t => by have := p t;omega) (r _ (by simp)) (r _ (by simp))
        (by rcases one with j|j|j <;> simp [j]) x
    · exact triple h s bad i v R c a b (by omega) (fun t => by rw [u];omega)
        (fun t => by have := p t;omega) (r _ (by simp)) (r _ (by simp))
        (by rcases one with j|j|j <;> simp [j]) x

end Ternary.OpalSmall
