import Ternary.QuillMass

/-! A sorted residual multiset. The rank test bounds the least remaining unit. -/
namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


/-- Support indices in nondecreasing rank, then binary order. -/
def tick (v : P4) (i : Fin 16) : Nat :=
  match i.val with
  | 0 => v.1.1.1.1
  | 1 => v.1.1.1.2
  | 2 => v.1.1.2.1
  | 3 => v.1.2.1.1
  | 4 => v.2.1.1.1
  | 5 => v.1.1.2.2
  | 6 => v.1.2.1.2
  | 7 => v.1.2.2.1
  | 8 => v.2.1.1.2
  | 9 => v.2.1.2.1
  | 10 => v.2.2.1.1
  | 11 => v.1.2.2.2
  | 12 => v.2.1.2.2
  | 13 => v.2.2.1.2
  | 14 => v.2.2.2.1
  | _ => v.2.2.2.2

def atom (i : Fin 16) : P4 :=
  (((((if i.val=0 then 1 else 0),
  (if i.val=1 then 1 else 0)),
  ((if i.val=2 then 1 else 0),
  (if i.val=5 then 1 else 0))),
  (((if i.val=3 then 1 else 0),
  (if i.val=6 then 1 else 0)),
  ((if i.val=7 then 1 else 0),
  (if i.val=11 then 1 else 0)))),
  ((((if i.val=4 then 1 else 0),
  (if i.val=8 then 1 else 0)),
  ((if i.val=9 then 1 else 0),
  (if i.val=12 then 1 else 0))),
  (((if i.val=10 then 1 else 0),
  (if i.val=13 then 1 else 0)),
  ((if i.val=14 then 1 else 0),
  (if i.val=15 then 1 else 0)))))

def tier (i : Fin 16) : Nat :=
  if i.val < 1 then 0 else if i.val < 5 then 1 else if i.val < 11 then 2
  else if i.val < 15 then 3 else 4

theorem tick_add (a b : P4) (i : Fin 16) :
    tick (add4 a b) i = tick a i + tick b i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem tick_atom : ∀ i j : Fin 16, tick (atom i) j = if i=j then 1 else 0 := by
  decide +kernel

theorem mass_atom : ∀ i : Fin 16, mass4 (atom i) = 1 := by decide +kernel

theorem atom_option : ∀ i : Fin 16, options[i.val]'(by change _ < 16; omega) =
    (i.val,pack (atom i)) := by decide +kernel

private theorem in_order : ∀ i j : Fin 16, i.val ≤ j.val → tier i ≤ tier j := by
  decide +kernel

theorem step_option {b k : Nat} {i : Fin 16} (p : b ≤ i.val) (r : tier i ≤ k) :
    (i.val,pack (atom i)) ∈ (options.take (sizeCap k)).drop b := by
  have q : i.val < sizeCap k := by
    unfold tier at r
    unfold sizeCap
    grind
  have u : i.val - b < ((options.take (sizeCap k)).drop b).length := by
    rw [List.length_drop,List.length_take,show options.length=16 by rfl]; omega
  apply List.mem_iff_getElem.mpr
  refine ⟨_,u,?_⟩
  rw [List.getElem_drop,List.getElem_take]
  simp only [Nat.add_sub_of_le p,atom_option]

def Within (a b : P4) := ∀ i : Fin 16, tick a i ≤ tick b i

theorem within_minus {u v : P4} (h : Within u v) : v = add4 u (minus4 v u) := by
  have e0 : u.1.1.1.1 ≤ v.1.1.1.1 := h 0
  have e1 : u.1.1.1.2 ≤ v.1.1.1.2 := h 1
  have e2 : u.1.1.2.1 ≤ v.1.1.2.1 := h 2
  have e3 : u.1.1.2.2 ≤ v.1.1.2.2 := h 5
  have e4 : u.1.2.1.1 ≤ v.1.2.1.1 := h 3
  have e5 : u.1.2.1.2 ≤ v.1.2.1.2 := h 6
  have e6 : u.1.2.2.1 ≤ v.1.2.2.1 := h 7
  have e7 : u.1.2.2.2 ≤ v.1.2.2.2 := h 11
  have e8 : u.2.1.1.1 ≤ v.2.1.1.1 := h 4
  have e9 : u.2.1.1.2 ≤ v.2.1.1.2 := h 8
  have e10 : u.2.1.2.1 ≤ v.2.1.2.1 := h 9
  have e11 : u.2.1.2.2 ≤ v.2.1.2.2 := h 12
  have e12 : u.2.2.1.1 ≤ v.2.2.1.1 := h 10
  have e13 : u.2.2.1.2 ≤ v.2.2.1.2 := h 13
  have e14 : u.2.2.2.1 ≤ v.2.2.2.1 := h 14
  have e15 : u.2.2.2.2 ≤ v.2.2.2.2 := h 15
  simp only [P0] at *
  iterate 4 all_goals apply Prod.ext
  all_goals simp only [add4,add,minus4,minus,shape,P0] <;> omega

def Later (u : P4) (b : Nat) := ∀ i, 0 < tick u i → b ≤ i.val

theorem tier_budget {e : P4} {i : Fin 16} (h : Later e i.val) :
    mass4 e * tier i ≤ height e := by
  have a (j : Fin 16) : tick e j * tier i ≤ tick e j * tier j := by
    by_cases u : 0 < tick e j
    · exact Nat.mul_le_mul_left _ (in_order _ _ (h j u))
    rw [show tick e j=0 by omega]; simp
  have a0 : e.1.1.1.1 * tier i ≤ e.1.1.1.1 * 0 := a 0
  have a1 : e.1.1.1.2 * tier i ≤ e.1.1.1.2 * 1 := a 1
  have a2 : e.1.1.2.1 * tier i ≤ e.1.1.2.1 * 1 := a 2
  have a3 : e.1.2.1.1 * tier i ≤ e.1.2.1.1 * 1 := a 3
  have a4 : e.2.1.1.1 * tier i ≤ e.2.1.1.1 * 1 := a 4
  have a5 : e.1.1.2.2 * tier i ≤ e.1.1.2.2 * 2 := a 5
  have a6 : e.1.2.1.2 * tier i ≤ e.1.2.1.2 * 2 := a 6
  have a7 : e.1.2.2.1 * tier i ≤ e.1.2.2.1 * 2 := a 7
  have a8 : e.2.1.1.2 * tier i ≤ e.2.1.1.2 * 2 := a 8
  have a9 : e.2.1.2.1 * tier i ≤ e.2.1.2.1 * 2 := a 9
  have a10 : e.2.2.1.1 * tier i ≤ e.2.2.1.1 * 2 := a 10
  have a11 : e.1.2.2.2 * tier i ≤ e.1.2.2.2 * 3 := a 11
  have a12 : e.2.1.2.2 * tier i ≤ e.2.1.2.2 * 3 := a 12
  have a13 : e.2.2.1.2 * tier i ≤ e.2.2.1.2 * 3 := a 13
  have a14 : e.2.2.2.1 * tier i ≤ e.2.2.2.1 * 3 := a 14
  have a15 : e.2.2.2.2 * tier i ≤ e.2.2.2.2 * 4 := a 15
  simp only [P0] at *
  simp only [height,mass4,c40,c41,c42,c43,c44,P0,Nat.add_mul]
  omega

theorem null_mass {e : P4} (h : mass4 e = 0) (u : P4) : add4 u e = u := by
  simp only [mass4,c40,c41,c42,c43,c44,P0] at h
  iterate 4 all_goals apply Prod.ext
  all_goals simp only [add4,add,shape,P0] <;> omega

private theorem selectLeast {p : Fin 16 → Prop} (x : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → i.val ≤ j.val := by
  suffices ∀ n : Nat, (∃ i, p i ∧ i.val ≤ n) → ∃ i, p i ∧ ∀ j, p j → i.val ≤ j.val by
    obtain ⟨i,a⟩ := x; exact this i.val ⟨i,a,Nat.le_refl _⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨i,u,v⟩
    exact ⟨i,u,by intros; omega⟩
  | succ n ih =>
    intro g
    by_cases y : ∃ i, p i ∧ i.val ≤ n
    · exact ih y
    obtain ⟨i,u,v⟩ := g
    refine ⟨i,u,fun j hj => ?_⟩
    have : ¬j.val ≤ n := fun b => y ⟨j,hj,b⟩
    omega

theorem next_unit {e : P4} {b : Nat} (h : 0 < mass4 e) (g : Later e b) :
    ∃ (i : Fin 16) (f : P4), b ≤ i.val ∧ mass4 e * tier i ≤ height e ∧
      e = add4 (atom i) f ∧ Later f i.val := by
  have live : ∃ i : Fin 16, 0 < tick e i := by
    apply Classical.byContradiction
    intro y
    have a0 : ¬0 < e.1.1.1.1 := fun h => y ⟨0,h⟩
    have a1 : ¬0 < e.1.1.1.2 := fun h => y ⟨1,h⟩
    have a2 : ¬0 < e.1.1.2.1 := fun h => y ⟨2,h⟩
    have a3 : ¬0 < e.1.2.1.1 := fun h => y ⟨3,h⟩
    have a4 : ¬0 < e.2.1.1.1 := fun h => y ⟨4,h⟩
    have a5 : ¬0 < e.1.1.2.2 := fun h => y ⟨5,h⟩
    have a6 : ¬0 < e.1.2.1.2 := fun h => y ⟨6,h⟩
    have a7 : ¬0 < e.1.2.2.1 := fun h => y ⟨7,h⟩
    have a8 : ¬0 < e.2.1.1.2 := fun h => y ⟨8,h⟩
    have a9 : ¬0 < e.2.1.2.1 := fun h => y ⟨9,h⟩
    have a10 : ¬0 < e.2.2.1.1 := fun h => y ⟨10,h⟩
    have a11 : ¬0 < e.1.2.2.2 := fun h => y ⟨11,h⟩
    have a12 : ¬0 < e.2.1.2.2 := fun h => y ⟨12,h⟩
    have a13 : ¬0 < e.2.2.1.2 := fun h => y ⟨13,h⟩
    have a14 : ¬0 < e.2.2.2.1 := fun h => y ⟨14,h⟩
    have a15 : ¬0 < e.2.2.2.2 := fun h => y ⟨15,h⟩
    simp only [mass4,c40,c41,c42,c43,c44,P0] at *; omega
  obtain ⟨i,p,q⟩ := selectLeast live
  have a : Within (atom i) e := by
    intro j
    rw [tick_atom]
    split
    · subst j; exact p
    · exact Nat.zero_le _
  have t := within_minus a
  refine ⟨i,minus4 e (atom i),g i p,tier_budget q,t,?_⟩
  intro j u
  apply q
  rw [t,tick_add]
  omega

end Ternary.Quill
