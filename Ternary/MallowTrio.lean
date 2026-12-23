import Ternary.MallowEnds

/-! Tests for one cut, keeping the three sections of that very cut together. -/
namespace Ternary.Mallow
open Lower Chart Joint Support Xylem Wren
open Active (Modular)
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

structure Trio (u v x y z : P3) : Prop where
  p : Face x
  q : Face y
  r : Face z
  total : u = add (add x y) z
  px : fits x v = true
  py : fits y v = true
  pz : fits z v = true

variable {u v x y z : P3}

theorem Trio.flip (h : Trio u v x y z) : Trio u v y x z :=
  ⟨h.q,h.p,h.r,by rw [h.total,plus_comm x y],h.py,h.px,h.pz⟩

theorem Trio.back (h : Trio u v x y z) : Trio u v x z y :=
  ⟨h.p,h.r,h.q,by rw [h.total,plus_assoc,plus_comm y z,← plus_assoc],h.px,h.pz,h.py⟩

theorem Trio.sorted (h : Trio u v x y z) :
    ∃ i j k, Trio u v i j k ∧ wt i ≤ wt j ∧ wt j ≤ wt k := by
  have alt : (wt x ≤ wt y ∧ wt y ≤ wt z) ∨ (wt x ≤ wt z ∧ wt z ≤ wt y) ∨
      (wt y ≤ wt x ∧ wt x ≤ wt z) ∨ (wt y ≤ wt z ∧ wt z ≤ wt x) ∨
      (wt z ≤ wt x ∧ wt x ≤ wt y) ∨ (wt z ≤ wt y ∧ wt y ≤ wt x) := by omega
  rcases alt with e|e|e|e|e|e
  · exact ⟨_,_,_,h,e⟩
  · exact ⟨_,_,_,h.back,e⟩
  · exact ⟨_,_,_,h.flip,e⟩
  · exact ⟨_,_,_,h.flip.back,e⟩
  · exact ⟨_,_,_,h.back.flip,e⟩
  · exact ⟨_,_,_,h.back.flip.back,e⟩

theorem Trio.size (h : Trio u v x y z) : wt u = wt x + wt y + wt z := by
  rw [h.total,wt_add,wt_add]

theorem first_add (x y : P3) : c31 (add x y) = c31 x + c31 y := by
  simp only [c31,add,shape]; ac_rfl

theorem next_add (x y : P3) : c32 (add x y) = c32 x + c32 y := by
  simp only [c32,add,shape]; ac_rfl

def early (x : P3) :=
  decide ((c30 x = 0 → 9 ≤ c31 x) ∧
    (c30 x = 0 → c31 x = 9 → x.1.1.2%3=0 ∧ x.1.2.1%3=0 ∧ x.2.1.1%3=0) ∧
    (c30 x = 2 → c32 x = 0 → 20 ≤ c31 x))

theorem Trio.low (h : Trio u v x y z) : early u = true := by
  unfold early
  apply decide_eq_true
  rw [h.total,pt_add,pt_add,first_add,first_add,next_add,next_add]
  have hx := h.p.blank; have hy := h.q.blank; have hz := h.r.blank
  refine ⟨?_,?_,?_⟩
  · intro h0
    have := hx (by simp only [P0] at *; omega); have := hy (by simp only [P0] at *; omega); have := hz (by simp only [P0] at *; omega)
    simp only [P0] at *; omega
  · intro h0 h1
    have := hx (by simp only [P0] at *; omega); have := hy (by simp only [P0] at *; omega); have := hz (by simp only [P0] at *; omega)
    have px := (h.p.thin (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)).1
    have py := (h.q.thin (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)).1
    have pz := (h.r.thin (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)).1
    simp only [aligned,add,shape,P0] at px py pz ⊢
    omega
  · intro h0 h2
    have := h.p.empty (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)
    have := h.q.empty (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)
    have := h.r.empty (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)
    simp only [P0] at *; omega

def checkRest (u v x y : P3) :=
  fits y v &&
  (let w := add x y
   fits w u &&
     (let r := minus u w
      fits r v && decide ((c30 r = 0 → c31 r = 5 → 2 ≤ c32 r) ∧
        (c30 r = 2 → c31 r = 4 → 1 ≤ c32 r))))

def bonus (u x : P3) : Prop :=
    2*u.1.1.2 + 2*x.1.1.2 ≤ 3*u.2.2.1 ∧
    2*u.1.2.1 + 2*x.1.2.1 ≤ 3*u.2.1.2 ∧
    2*u.2.1.1 + 2*x.2.1.1 ≤ 3*u.1.2.2

private theorem pay11 {x : P3} (h : x ∈ small11) : c30 x = 0 ∧ bonus x x := by
  simp only [small11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> unfold bonus <;> decide +kernel

theorem Trio.pay (h : Trio u v x y z) (e : x ∈ small11)
    (p : c30 u = 0) (q : c31 u = 9) (r : c32 u ≤ 13) : bonus u x := by
  rw [h.total,pt_add,pt_add] at p
  rw [h.total,first_add,first_add] at q
  rw [h.total,next_add,next_add] at r
  have := h.p.blank (by simp only [P0] at *; omega); have := h.q.blank (by simp only [P0] at *; omega); have := h.r.blank (by simp only [P0] at *; omega)
  have := (h.p.thin (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)).2.1
  obtain ⟨_,by1,by2⟩ := h.q.thin (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)
  obtain ⟨_,bz1,bz2⟩ := h.r.thin (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)
  have hy := by2 (by simp only [P0] at *; omega)
  have hz := bz2 (by simp only [P0] at *; omega)
  have hx := (pay11 e).2
  simp only [h.total,add,shape,bonus,across,P0] at hx hy hz ⊢
  omega

def checkLead (u v x : P3) (s : Nat) :=
  fits x v &&
  if s = 34 then small11.any (checkRest u v x) else
  decide (c30 u ≤ 4*(c30 v/2) ∧
    (c30 u = 0 → c31 u = 9 → c32 u ≤ 13 →
       2*u.1.1.2 + 2*x.1.1.2 ≤ 3*u.2.2.1 ∧
       2*u.1.2.1 + 2*x.1.2.1 ≤ 3*u.2.1.2 ∧
       2*u.2.1.1 + 2*x.2.1.1 ≤ 3*u.1.2.2))

def screening (u v : P3) :=
  decide (36 ≤ wt u) || small11.any (fun x => checkLead u v x (wt u))

theorem Trio.screen (a : Trio u v x y z) (limit : 34 ≤ wt u) :
    screening u v = true := by
  obtain ⟨i,j,k,h,e,f⟩ := a.sorted
  have sz := h.size
  have := h.p.floor
  simp only [screening,Bool.or_eq_true,decide_eq_true_eq]
  by_cases big : 36 ≤ wt u
  · exact .inl big
  have ei := h.p.opt (by omega)
  refine Or.inr (List.any_eq_true.mpr ⟨i,ei,?_⟩)
  simp only [checkLead,h.px,Bool.true_and]
  split
  · refine List.any_eq_true.mpr ⟨j,h.q.opt (by omega),?_⟩
    have rest := h.r.residual
    simp only [checkRest,h.py,h.total,fits_add,cancel,h.pz,Bool.true_and]
    exact decide_eq_true rest
  · apply decide_eq_true
    refine ⟨?_, h.pay ei⟩
    rw [h.total,pt_add,pt_add,(pay11 ei).1]
    have := pt_le h.py; have := pt_le h.pz
    have := h.q.even; have := h.r.even
    simp only [P0] at *
    omega

theorem axis_trio {L : List (Box 4)} (h : Modular L) (i : Fin 4) :
    Trio (mass (part L i false) (part L i true)) (add (part L i false) (part L i true))
      (raw3 (restrictList L i 0)) (raw3 (restrictList L i 1)) (raw3 (restrictList L i 2)) := by
  have e (m : Word Bool 3) := Joint.together L i m
  simp only [sum3,Nat.two_mul] at e
  have g (v : Fin 3) :
      fits (raw3 (restrictList L i v)) (add (part L i false) (part L i true)) = true := by
    simp only [Xylem.fits,part,add,shape,raw3,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨decide_eq_true (Joint.cap L i _ v), decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩,
      decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩
  refine ⟨face (Active.Modular.restrict h i _),face (Active.Modular.restrict h i _),
    face (Active.Modular.restrict h i _),?_,g _,g _,g _⟩
  simp only [Xylem.mass,part,add,shape,raw3,Prod.mk.injEq]
  exact ⟨⟨⟨e _,e _⟩,e _,e _⟩,⟨e _,e _⟩,e _,e _⟩


end Ternary.Mallow
