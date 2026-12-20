import Ternary.FiberPairExample

/-! A perfect incidence matching for the sharp ten-box example.
The base-six digit at a ternary point is its assigned direction;
digit 5 means the point is outside the support. -/
namespace Ternary.FiberPair.Example.Matching

abbrev P := Fin 5 → Fin 3
def mk (a b c d e : Fin 3) : P := fun i => word a b c d e i.val
def asWord (p : P) : W := word (p 0) (p 1) (p 2) (p 3) (p 4)
def replace (p : P) (i : Fin 5) (z : Fin 3) : P := fun j => if i=j then z else p j

def owner (p : P) : Nat :=
  let k := (p 0).val + 3*(p 1).val + 9*(p 2).val + 27*(p 3).val + 81*(p 4).val
  1072119756440161921654967974560973929970328576592205932555178503798944291364526313629051375880982227620993956268337663704947902888506732372137411310427912798681271336817869483688282393854975
    / 6^k % 6

def test (a b c : Nat) (i : Fin 5) : Bool :=
  let hits := (if a=i.val then 1 else 0) + (if b=i.val then 1 else 0) +
    (if c=i.val then 1 else 0)
  hits == (if a<5 ∧ b<5 ∧ c<5 then 1 else 0)

private theorem each (Q : P → Prop) (h : ∀ a b c d e, Q (mk a b c d e)) (p : P) : Q p := by
  have e : mk (p 0) (p 1) (p 2) (p 3) (p 4) = p := by
    funext i
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [←e]; exact h _ _ _ _ _

set_option maxHeartbeats 3000000 in
theorem checkPoint (p : P) : 0 < freq axes boxes (asWord p) ↔ owner p < 5 := by
  refine each (fun p => 0 < freq axes boxes (asWord p) ↔ owner p < 5) ?_ p
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem checkLine (p : P) (i : Fin 5) (h : p i = 0) :
    test (owner (replace p i 0)) (owner (replace p i 1)) (owner (replace p i 2)) i = true := by
  refine each (fun p => ∀ i : Fin 5, p i = 0 →
    test (owner (replace p i 0)) (owner (replace p i 1)) (owner (replace p i 2)) i = true) ?_ p i h
  decide +kernel

theorem repl (p : P) (i : Fin 5) (x y : Fin 3) :
    replace (replace p i x) i y = replace p i y := by
  funext j; by_cases h : i=j <;> simp [replace,h]

theorem back (p : P) (i : Fin 5) : replace p i (p i) = p := by
  funext j; by_cases h : i=j <;> simp [replace,h]

abbrev Positive := {p : P // 0 < freq axes boxes (asWord p)}

structure Complete where
  anchor : P
  axis : Fin 5
  zero : anchor axis = 0
  all : ∀ z, 0 < freq axes boxes (asWord (replace anchor axis z))

def LiesOn (l : Complete) (p : Positive) : Prop :=
  replace p.val l.axis 0 = l.anchor

theorem assignedUnique (l : Complete) :
    ∃ z, owner (replace l.anchor l.axis z) = l.axis.val ∧
      ∀ w, owner (replace l.anchor l.axis w) = l.axis.val → w = z := by
  have h := checkLine l.anchor l.axis l.zero
  have occ (z) := (checkPoint _).mp (l.all z)
  have := occ 0; have := occ 1; have := occ 2
  simp only [test,beq_iff_eq,ite_eq_left (And.intro (occ 0) (And.intro (occ 1) (occ 2)))] at h
  have disj : (owner (replace l.anchor l.axis 0) = l.axis.val ∧
      owner (replace l.anchor l.axis 1) ≠ l.axis.val ∧ owner (replace l.anchor l.axis 2) ≠ l.axis.val) ∨
      (owner (replace l.anchor l.axis 0) ≠ l.axis.val ∧
      owner (replace l.anchor l.axis 1) = l.axis.val ∧ owner (replace l.anchor l.axis 2) ≠ l.axis.val) ∨
      (owner (replace l.anchor l.axis 0) ≠ l.axis.val ∧
      owner (replace l.anchor l.axis 1) ≠ l.axis.val ∧ owner (replace l.anchor l.axis 2) = l.axis.val) := by
    split at h <;> split at h <;> split at h <;> omega
  by_cases a : owner (replace l.anchor l.axis 0) = l.axis.val
  · refine ⟨0,a,?_⟩
    intro w
    rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;> omega
  by_cases b : owner (replace l.anchor l.axis 1) = l.axis.val
  · refine ⟨1,b,?_⟩
    intro w
    rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;> omega
  refine ⟨2,by omega,?_⟩
  intro w
  rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;> omega

theorem completeThrough (p : Positive) (i : Fin 5) (e : owner p.val = i.val) :
    ∀ z, 0 < freq axes boxes (asWord (replace p.val i z)) := by
  have h := checkLine (replace p.val i 0) i (by simp [replace])
  simp only [test,repl,beq_iff_eq] at h
  have eq : owner (replace p.val i (p.val i)) = i.val := by rw [back]; exact e
  have t : 0 < (if owner (replace p.val i 0) = i.val then 1 else 0) +
      (if owner (replace p.val i 1) = i.val then 1 else 0) +
      (if owner (replace p.val i 2) = i.val then 1 else 0) := by
    rcases (show p.val i=0 ∨ p.val i=1 ∨ p.val i=2 by omega) with u|u|u <;> rw [u] at eq <;> rw [ite_eq_left eq] <;> omega
  rw [h] at t
  have u : owner (replace p.val i 0) < 5 ∧ owner (replace p.val i 1) < 5 ∧
      owner (replace p.val i 2) < 5 := by split at t <;> omega
  intro z
  apply (checkPoint _).mpr
  rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl <;> omega

noncomputable def choice (l : Complete) : Fin 3 := Classical.choose (assignedUnique l)

noncomputable def select (l : Complete) : Positive :=
  ⟨replace l.anchor l.axis (choice l), l.all _⟩

theorem selectOn (l : Complete) : LiesOn l (select l) := by
  unfold LiesOn select
  dsimp only
  rw [repl]
  exact l.zero ▸ back l.anchor l.axis

theorem selectOwner (l : Complete) : owner (select l).val = l.axis.val :=
  (Classical.choose_spec (assignedUnique l)).1

theorem selectInjective : Function.Injective select := by
  intro a b he
  have ho := selectOwner a
  rw [he,selectOwner] at ho
  have hx : b.axis = a.axis := Fin.ext ho
  have ha := selectOn a; have hb := selectOn b
  unfold LiesOn at ha hb
  rw [he,←hx,hb] at ha
  cases a; cases b; congr
  · exact ha.symm
  · exact hx.symm

theorem selectSurjective : Function.Surjective select := by
  intro p
  let i : Fin 5 := ⟨owner p.val,(checkPoint _).mp p.property⟩
  let l : Complete := ⟨replace p.val i 0, i, by simp [replace], by
    intro z; rw [repl]; exact completeThrough p i rfl z⟩
  have eq : owner (replace l.anchor l.axis (p.val i)) = l.axis.val := by
    change owner (replace (replace p.val i 0) i (p.val i)) = i.val
    rw [repl,back]
  have co : p.val i = choice l := (Classical.choose_spec (assignedUnique l)).2 _ eq
  refine ⟨l,Subtype.ext ?_⟩
  change replace (replace p.val i 0) i (choice l) = p.val
  rw [←co,repl,back]

/-- An incidence-preserving bijection from the full lines to the support.
Restricting it gives distinct representatives for every subfamily. -/
theorem perfect :
    ∃ f : Complete → Positive, Function.Injective f ∧ Function.Surjective f ∧
    ∀ l, LiesOn l (f l) :=
  ⟨select,selectInjective,selectSurjective,selectOn⟩

end Ternary.FiberPair.Example.Matching
