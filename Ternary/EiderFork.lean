import Ternary.EiderVacancy

namespace Ternary.Eider
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}

/-! The common omission list and a cyclic sum on three axes. -/

section
def turn (F : Map3) : Map3 := fun a b c => F c a b

/-- One list, shared even by sections of high multiplicity. -/
def Realized (F : Map3) : Prop :=
  ∃ (α : Type) (l : List α) (u v w : α → Ink), ∀ a b c, 2*F a b c=pairs3 l u v w a b c

structure Stack (F : Map3) : Prop where
  side : ∀ a, Frame (pageX F a)
  middle : ∀ b, Frame (pageY F b)
  top : ∀ c, Frame (pageZ F c)
  link : ∀ a b c, 2*miss (pageZ F c) a b ≤ sum3 (fun z => miss (pageZ F z) a b)

variable {F : Map3}

theorem Realized.rotate (h : Realized F) : Realized (turn F) := by
  obtain ⟨α,l,u,v,w,hp⟩ := h
  refine ⟨α,l,v,w,u,fun a b c => ?_⟩
  rw [turn,hp]
  unfold pairs3; apply congrArg; funext e; ac_rfl

theorem Realized.stack (h : Realized F) : Stack F := by
  obtain ⟨α,l,u,v,w,hp⟩ := h
  have hh (c a b : Ink) : 2*pageZ F c a b =
      pairs2 l (fun e => allow (w e) c) u v a b := by
    rw [pageZ,hp]
    unfold pairs2 pairs3; apply congrArg; funext e; simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    exact frame_of_words (l:=l) (w:=fun e => allow (u e) a) (u:=v) (r:=w) (hp a)
  · intro b
    apply frame_of_words (l:=l) (w:=fun e => allow (v e) b) (u:=u) (r:=w)
    intro a c
    rw [pageY,hp]
    unfold pairs2 pairs3; apply congrArg; funext e; simp [Nat.mul_assoc,Nat.mul_comm]
  · exact fun c => frame_of_words (hh c)
  · intro a b c
    let g (e : α) := pinAt (u e) a * pinAt (v e) b
    have he (t : Ink) : miss (pageZ F t) a b = shade l g w t := by
      rw [miss_count (hh t)]
      unfold omitted shade g
      apply congrArg; funext e; simp [Nat.mul_assoc,Nat.mul_comm]
    rw [he,funext he,shade_sum]
    exact Nat.mul_le_mul_left 2 (shade_le l g w c)


theorem Stack.book (h : Stack F) (hb : ∀ a b c, F a b c≤1) : Book F :=
  ⟨fun a => (h.side a).light (hb a),
    fun b => (h.middle b).light (fun a t => hb a b t),
    fun c => (h.top c).light (fun a b => hb a b c),h.link⟩

theorem Stack.vertical (h : Stack F) (a b c : Ink) :
    2*F a b c ≤ sum3 (F a b) := (h.side a).hor b c

def volume3 (F : Map3) := sum3 (fun t => area (pageZ F t))

theorem volume_rotate (F : Map3) : volume3 (turn F) = volume3 F := area_exchange F

theorem volume_mono {G : Map3} (h : ∀ a b c, F a b c ≤ G a b c) :
    volume3 F ≤ volume3 G :=
  ternary_le fun c => grid_le (fun a b => h a b c)

theorem volume_one (F : Map3) (a b c : Ink) : F a b c ≤ volume3 F :=
  Nat.le_trans (grid_one (pageZ F c) a b) (one3 (fun t => area (pageZ F t)) c)

theorem volume_line (F : Map3) (a b : Ink) : sum3 (F a b) ≤ volume3 F :=
  ternary_le fun t => grid_one (pageZ F t) a b

theorem sum3_two (f : Ink → Nat) {a b : Ink} (ha : a≠b) : f a+f b≤sum3 f := by
  obtain ⟨z,hz,ht⟩ := last_ink ha
  rw [shuffled _ (Ne.symm ha) hz (Ne.symm ht)]
  omega
end

/-! Exclusion of a second orientation and propagation of a fifth word. -/

section
/-- Both transverse moves open the same empty line in the third direction. -/
def Fork (F : Map3) (x y : Ink) : Prop := ∀ t, Corner (pageZ F t) x y

variable {F : Map3} {a b : Ink}

theorem Fork.excludes (h : Fork F x y) (p : Fork (turn F) a b) : False := by
  by_cases e : a=y
  · subst a
    obtain ⟨s,_,hs,_,_⟩ := other_two x
    have hh : F s y b=0 := (p s).zero
    have ht : F s y b=1 := (h b).col _ hs
    omega
  have hh : F x a b=0 := (p x).zero
  have ht : F x a b=1 := (h b).row _ e
  omega

theorem Fork.heavy (h : Fork F x y) (r : Realized F) : ∃ a b c, 2≤F a b c := by
  apply Classical.byContradiction
  intro e
  have hsmall (a b c : Ink) : turn (turn F) a b c≤1 := by
    have q : ¬2≤F b c a := fun hu => e ⟨_,_,_,hu⟩
    unfold turn; omega
  obtain ⟨i,_,hi,_,_⟩ := other_two x
  obtain ⟨j,_,hj,_,_⟩ := other_two y
  exact (r.rotate.rotate.stack.book hsmall).block (y:=x) (z:=y)
    (fun t => (h t).zero) ⟨i,fun t => (h t).col _ hi⟩ ⟨j,fun t => (h t).row _ hj⟩

def population (F : Map3) := volume3 (fun a b c => big (F a b c))

theorem Fork.thin (h : Fork F x y) (s : Stack F) (n : population F<4) (c : Ink) :
    mass2 (pageZ F c)=4 := by
  let f (t : Ink) := miss (pageZ F t) x y
  have hd (t : Ink) : f t+4=mass2 (pageZ F t) :=
    Corner.defect (s.top t) (h t)
  have ht (t : Ink) (q : 0<f t) : 2≤loads (pageZ F t) :=
    (s.top t).extra (by have := hd t; omega) (h t).zero
  have hh := hd c
  by_cases hc : f c=0
  · omega
  have hp : 2*f c ≤ sum3 f := s.link x y c
  obtain ⟨a,b,ha,hb,hab⟩ := other_two c
  rw [shuffled _ ha hb hab] at hp
  have e : population F=loads (pageZ F c)+loads (pageZ F a)+loads (pageZ F b) :=
    shuffled (fun t => loads (pageZ F t)) ha hb hab
  have := ht c (by omega)
  rcases (show 0<f a ∨ 0<f b by omega) with ea|eb
  · have := ht a ea; omega
  have := ht b eb; omega
end

end Ternary.Eider
