import Ternary.NettleCatalog

/-! Tests of all three children on the same coordinate. A width of 37 needs
only a cap test if an eleven-box child is possible. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

structure Entry (x : P3) : Prop extends Face x where
  many : wt x = 12 → x ∈ catalog
  gate : gate3 x = true

theorem entry {A : List (Box 3)} (h : Modular A) : Entry (raw3 A) :=
  ⟨face h,twelve h,test3 h⟩

structure Section (u v x y z : P3) : Prop where
  p : Entry x
  q : Entry y
  r : Entry z
  total : u = add (add x y) z
  px : fits x v = true
  py : fits y v = true
  pz : fits z v = true

variable {u v x y z : P3}

theorem Section.flip (h : Section u v x y z) : Section u v y x z :=
  ⟨h.q,h.p,h.r,by rw [h.total,plus_comm x y],h.py,h.px,h.pz⟩

theorem Section.back (h : Section u v x y z) : Section u v x z y :=
  ⟨h.p,h.r,h.q,by rw [h.total,plus_assoc,plus_comm y z,← plus_assoc],h.px,h.pz,h.py⟩

theorem Section.sorted (h : Section u v x y z) :
    ∃ i j k, Section u v i j k ∧ wt i ≤ wt j ∧ wt j ≤ wt k := by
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

theorem Section.size (h : Section u v x y z) : wt u = wt x + wt y + wt z := by
  rw [h.total,wt_add,wt_add]

theorem bundle {L : List (Box 4)} (h : Modular L) (i : Fin 4) :
    Section (mass (part L i false) (part L i true)) (add (part L i false) (part L i true))
      (raw3 (restrictList L i 0)) (raw3 (restrictList L i 1)) (raw3 (restrictList L i 2)) := by
  have e (m : Word Bool 3) := Joint.together L i m
  simp only [sum3,Nat.two_mul] at e
  have g (v : Fin 3) :
      fits (raw3 (restrictList L i v)) (add (part L i false) (part L i true)) = true := by
    simp only [Xylem.fits,part,add,shape,raw3,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨decide_eq_true (Joint.cap L i _ v), decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩,
      decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩,decide_eq_true (Joint.cap L i _ v)⟩
  refine ⟨entry (Active.Modular.restrict h i _),entry (Active.Modular.restrict h i _),
    entry (Active.Modular.restrict h i _),?_,g _,g _,g _⟩
  simp only [Xylem.mass,part,add,shape,raw3,Prod.mk.injEq]
  exact ⟨⟨⟨e _,e _⟩,e _,e _⟩,⟨e _,e _⟩,e _,e _⟩


private theorem fanLast {p q r : Nat} (h : grid3 0 0 0 3 p q r = true)
    (hq : q ≤ 2) (hr : r ≤ 2) : 4 ≤ p := by
  have test : ∀ i : Fin 4, ∀ j k : Fin 3, grid3 0 0 0 3 i.val j.val k.val = false := by
    decide +kernel
  apply Nat.le_of_not_gt
  intro hp
  have := test ⟨p,hp⟩ ⟨q,by omega⟩ ⟨r,by omega⟩
  change grid3 0 0 0 3 p q r = false at this
  rw [h] at this
  contradiction

def triangle (u v : P3) := decide (c30 u=0 → u.1.1.2=0 → u.1.2.1=0 → u.2.1.1=9 →
  v.2.1.2 ≤ 2 → v.2.2.1 ≤ 2 → 12 ≤ u.1.2.2)

theorem Section.triangle_ok (h : Section u v x y z) : triangle u v = true := by
  unfold triangle
  apply decide_eq_true
  intro ha hi hj hk q r
  have chargeLast (t : P3) (ht : Entry t) (f : fits t v = true) (a : c30 t=0)
      (i : t.1.1.2=0) (j : t.1.2.1=0) (k : t.2.1.1=3) : 4 ≤ t.1.2.2 := by
    have g := ht.gate
    simp only [gate3,a,i,j,k] at g
    simp only [Xylem.fits,Bool.and_eq_true,decide_eq_true_eq,P0] at f
    exact fanLast g (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)
  rw [h.total,pt_add,pt_add] at ha
  rw [h.total] at hi hj hk ⊢
  simp only [add,shape,P0] at hi hj hk ⊢
  simp only [P0] at ha
  have a1 := h.p.blank (by simp only [P0] at *; omega)
  have a2 := h.q.blank (by simp only [P0] at *; omega)
  have a3 := h.r.blank (by simp only [P0] at *; omega)
  simp only [c31,P0] at a1 a2 a3
  have := chargeLast x h.p h.px (by simp only [P0] at *; omega) (by simp only [P0] at *; omega) (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)
  have := chargeLast y h.q h.py (by simp only [P0] at *; omega) (by simp only [P0] at *; omega) (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)
  have := chargeLast z h.r h.pz (by simp only [P0] at *; omega) (by simp only [P0] at *; omega) (by simp only [P0] at *; omega) (by simp only [P0] at *; omega)
  simp only [P0] at *; omega

def tailTest (u v x y : P3) (n : Nat) : Bool :=
  let w := add x y
  fits w u && (let r := minus u w
    fits r v && (if n = 12 then catalog.contains r else gate3 r))

def choices (u v x : P3) (s : Nat) :=
  let use := fun (y : P3) => fits y v && tailTest u v x y (s-11)
  let use12 := fun (y : P3) => tailTest u v x y (s-12)
  fits x v && (decide (26 ≤ s) || small11.any use ||
    (decide (24 ≤ s) && (catalog.filter (fun y => fits y v)).any use12))

def screen (u v : P3) :=
  let n := wt u
  decide (38 ≤ n) || (triangle u v && (small11.any (fun x => choices u v x (n-11)) ||
    (decide (36 ≤ n) && catalog.any (fun x => choices u v x (n-12)))))

theorem Section.last (h : Section u v x y z) :
    tailTest u v x y (wt z) = true := by
  simp only [tailTest,h.total,fits_add,cancel,h.pz,Bool.true_and]
  split
  · rename_i he
    exact List.contains_iff_mem.mpr (h.r.many he)
  exact h.r.gate

theorem Section.first (h : Section u v x y z) (b : wt y ≤ wt z) :
    choices u v x (wt u-wt x) = true := by
  have sz := h.size
  have := h.q.floor
  simp only [choices,h.px,Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases l : 26 ≤ wt u-wt x
  · exact Or.inl (Or.inl l)
  by_cases m : wt y = 11
  · refine Or.inl (Or.inr (List.any_eq_true.mpr ⟨y,h.q.opt m,?_⟩))
    rw [show wt u-wt x-11=wt z by omega,h.py,h.last]; rfl
  refine Or.inr ⟨by omega,List.any_eq_true.mpr ⟨y,List.mem_filter.mpr ⟨h.q.many (by omega),h.py⟩,?_⟩⟩
  rw [show wt u-wt x-12=wt z by omega]
  exact h.last

theorem Section.screen_ok (a : Section u v x y z) : screen u v = true := by
  obtain ⟨i,j,k,h,e,f⟩ := a.sorted
  have sz := h.size
  have := h.p.floor
  simp only [screen,h.triangle_ok,Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases big : 38 ≤ wt u
  · exact .inl big
  apply Or.inr
  by_cases m : wt i=11
  · refine .inl (List.any_eq_true.mpr ⟨i,h.p.opt m,?_⟩)
    rw [← m]
    exact h.first f
  have mm : wt i = 12 := by omega
  refine .inr ⟨by omega,List.any_eq_true.mpr ⟨i,h.p.many mm,?_⟩⟩
  rw [← mm]
  exact h.first f

end Ternary.Nettle
