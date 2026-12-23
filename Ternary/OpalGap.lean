import Ternary.OpalShort
import Ternary.OpalDeep
import Ternary.OpalProfile
import Ternary.OpalAxis

/-! At sixteen occurrences a loss of two is impossible. A quiet coordinate
in a first loss of one forces equality on all three of its faces. -/
namespace Ternary.Opal
open Lower Chart DawnMix CometCore HaloAxis KiteCore
set_option maxHeartbeats 3000000
variable {d : Nat} {A M : List (Box (d+1))}

theorem rigid (h : Mixed A M) (s : A.length=16) (bad : A.length+M.length<2^(d+1))
    (big : 18*2^(d+1) ≤ CometCore.weight A) : OpalQuiet.Shape A := by
  have p := EmberLift.twice h
  intro i
  by_cases c : Changes A i
  · left
    apply Mint.pairs
    have a := Mint.noUnit (LimeFree.evenSingles (A:=A) (fun t => by have := h t;omega) i)
    rw [LimeProfile.singles] at a
    have b := OpalShort.notTwo h s bad i
    by_cases l : 3 ≤ total A (flag i)
    · obtain ⟨v,_,u⟩ := OpalProfile.short p s big i c l
      exact False.elim (OpalShort.double h s bad i v u)
    omega
  exact OpalDeep.shape p s big i c

private theorem flagEq (i : Fin (d+1)) (r : Side)
    (t : ∀ b ∈ A, axis b i=r) :
    total A (flag i) = A.length * (2-size r) := by
  induction A with
  | nil => simp
  | cons a L ih =>
    rw [total_cons,show flag i a = 2-size r by rw [flag,t a List.mem_cons_self],
      ih (fun b m => t b (List.mem_cons_of_mem a m)),List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem common (i : Fin (d+1)) (v : Fin 3)
    (t : ∀ b ∈ A, axis b i=.one v) : total A (flag i)=A.length ∧
    ∀ w, (restrictList A i w).length=if w=v then A.length else 0 := by
  constructor
  · rw [flagEq i _ t,(by decide : ∀ w, size (.one w)=1) v,Nat.mul_one]
  intro w
  induction A with
  | nil => simp [restrictList]
  | cons a L ih =>
    have e := ih (fun b m => t b (List.mem_cons_of_mem a m))
    by_cases eq : w=v
    · simp [restrictList,t a List.mem_cons_self,Side.hit,eq] at e ⊢
      exact e
    simp [restrictList,t a List.mem_cons_self,Side.hit,eq] at e ⊢
    exact e

theorem maskMin (h : Mixed A M) (s : A.length=16) (a : OpalQuiet.Shape A)
    (i : Fin (d+1)) : 2^d ≤ total M (flag i)+18 := by
  have thin := OpalDeep.thin (EmberLift.twice h) s a
  have t := KiteCore.starPrice h i
  have r := LimeCore.twiceStar (EmberLift.twice h) i
  apply Nat.le_of_not_gt;intro l
  have := Nat.mul_le_mul_left (2^d) (show total M (flag i)+19≤2^d by omega)
  rw [Nat.mul_add] at this
  rw [Nat.pow_succ] at thin
  omega

theorem almost (D : Nat) : ∀ L U : List (Box D), Mixed L U → L.length≤16 →
    2^D ≤ L.length+U.length+1 := by
  induction D with
  | zero => intros;omega
  | succ n ih =>
    intro L U h size
    apply Nat.le_of_not_gt;intro gap
    have bad : L.length+U.length<2^(n+1) := by omega
    have s : L.length=16 := by have := sixteen h bad;omega
    have g := Lime.demand h (k:=2) (by omega)
    rw [s] at g
    have a := rigid h s bad g
    obtain ⟨i,v,t⟩ : ∃ i v, ∀ b ∈ L, axis b i=.one v := by
      apply Classical.byContradiction;intro no
      have b := Wall.barrier L U (by intro z;rw [z] at s;contradiction)
        (fun b m => NovaChangeTwo.allPair b (fun i =>
          ((a i).resolve_right (fun z=>no ⟨i,z⟩)) b m)) h
      omega
    obtain ⟨f,p⟩ := common i v t
    have u := maskMin h s a i
    have e (w : Fin 3) : 2^n ≤ (restrictList L i w).length+(restrictList U i w).length+
        (if w=v then 1 else 0) := by
      by_cases eq : w=v
      · rw [ite_eq_left eq]
        exact ih _ _ (sliceMixed h i w) (by rw [p,ite_eq_left eq,s];decide)
      rw [ite_eq_right eq,Nat.add_zero]
      exact throughFifteen n _ _ (sliceMixed h i w) (by rw [p,ite_eq_right eq];decide)
    have l := NovaCover.lengths L i
    have m := NovaCover.lengths U i
    rw [LimeProfile.singles,sum3] at l m
    rw [Nat.pow_succ] at gap
    have x := e 0;have y := e 1;have z := e 2
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
      simp only [↓reduceIte,show (0:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,
        show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,
        show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at x y z <;> omega

theorem unitGap {D : Nat} {L U : List (Box D)} (h : Mixed L U)
    (s : L.length≤16) (bad : L.length+U.length<2^D) :
    L.length=16 ∧ L.length+U.length+1=2^D := by
  have := almost _ _ _ h s
  have := sixteen h bad
  omega

theorem quietSharp (h : Mixed A M) (s : A.length=16)
    (bad : A.length+M.length<2^(d+1))
    (lo : ∀ j w, 2^d ≤ (restrictList A j w).length+(restrictList M j w).length)
    (i : Fin (d+1)) (q : ¬ Changes A i) :
    (∃ v, ∀ b ∈ A, axis b i=.one v) ∧ OpalQuiet.Shape A ∧
    18*2^(d+1) ≤ CometCore.weight A ∧ 48*CometCore.weight A ≤ 880*2^(d+1) ∧
    total M (flag i)+18=2^d ∧
    ∀ v, (restrictList A i v).length+(restrictList M i v).length=2^d := by
  have p := EmberLift.twice h
  have u := Lime.demand h (k:=1) (by omega)
  rw [s] at u
  obtain ⟨r,t⟩ := OpalDeep.unitUniform p s u i q
  have l := KiteCore.faces lo
  have f := KiteCore.seven h q l bad
  obtain ⟨v,w⟩ : ∃ v, ∀ b ∈ A, axis b i=.one v := by
    cases r with
    | one v => exact ⟨v,t⟩
    | omitOne j =>
      rw [flagEq i _ t,(by decide : ∀ x, size (.omitOne x)=2) j] at f
      omega
  have k := (common i v w).1
  have y := room h i l bad
  rw [k,s] at y
  have g : 18*2^(d+1) ≤ CometCore.weight A := by
    have b := Nat.mul_le_mul_left (2^d) y
    have c := KiteCore.starPrice h i
    have r := LimeCore.twiceStar p i
    rw [Nat.pow_succ]
    grind
  have a := rigid h s bad g
  have m := maskMin h s a i
  refine ⟨⟨v,w⟩,a,g,OpalDeep.upper p s a,by omega,?_⟩
  have b := NovaCover.lengths A i
  have c := NovaCover.lengths M i
  rw [LimeProfile.singles,sum3] at b c
  have := lo i 0;have := lo i 1;have := lo i 2
  rw [Nat.pow_succ] at bad
  intro j
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega

theorem large (h : Mixed A M) (s : A.length=16) (bad : A.length+M.length<2^(d+1))
    (lo : ∀ j w, 2^d ≤ (restrictList A j w).length+(restrictList M j w).length)
    (dim : 15≤d+1) :
    OpalQuiet.Shape A ∧ 18*2^(d+1) ≤ CometCore.weight A ∧
    ∃ i, total M (flag i)+18=2^d ∧
      ∀ v, (restrictList A i v).length+(restrictList M i v).length=2^d := by
  obtain ⟨i,q⟩ := KiteCore.normal h bad (by omega)
  obtain ⟨_,a,g,_,f⟩ := quietSharp h s bad lo i q
  exact ⟨a,g,i,f⟩

end Ternary.Opal
