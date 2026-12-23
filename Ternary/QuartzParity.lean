import Ternary.PeakMatch
import Ternary.BeaconPrice

/-! Star lines of arbitrary even lists. The half-trace bit need not
be constant; its four values on a line still have even sum. -/
namespace Ternary.Quartz
open Lower Chart SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon
set_option maxHeartbeats 2600000
variable {d : Nat} {A : List (Box d)} {x : Window d} {i : Fin d}

private def single (x : Window d) (b : Box d) :=
  sumI (fun i => if axis x i = none then markAt x b i else 0)

private theorem product (x : Window d) (b : Box d) :
    vol x b % 4 = (oddHit x b + 2*single x b) % 4 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have decomp : single x b = (if x.1 = none then isPair b.1 * vol x.2 b.2 else 0) +
        overlap x.1 b.1 * single x.2 b.2 := by
      unfold single;rw [sumI,←sumI_mul]
      congr 1;apply congrArg sumI;funext j
      simp only [axis,markAt,Fin.cases_succ]
      by_cases z : axis x.2 j=none <;> simp [z]
    have t := ih x.2 b.2
    unfold oddHit at *
    rw [decomp,vol]
    cases a : x.1 with
    | none =>
      have e : overlap none b.1 = 1+isPair b.1 := by
        cases b.1 with | one v | omitOne v => revert v;decide
      rw [e]
      cases b.1 <;> simp [isPair] <;> omega
    | some v =>
      have e : overlap (some v) b.1 = 0 ∨ overlap (some v) b.1 = 1 := by
        cases b.1 <;> simp [overlap,Side.hit] <;> grind
      rcases e with e|e <;> simp [e,t]

theorem mod4 (A : List (Box d)) (x : Window d) :
    total A (vol x) % 4 = (count A x+2*carry A x) % 4 := by
  have z : sumI (term A x) = total A (single x) := by
    unfold single;rw [←sumI_swap]
    apply congrArg sumI;funext j
    by_cases h : axis x j=none <;> simp [term,h,field,total_const]
  rw [carry,z,count]
  clear z
  induction A with
  | nil => rfl
  | cons b L ih => simp only [total_cons];have := product x b;omega

theorem even (p : FlareCut.Balanced A) (x : Window d) : count A x % 2 = 0 :=
  (CometInd.totalMod A (vol x)).trans (FlareCut.evenTotal p x)

theorem lineMod (p : FlareCut.Balanced A) (i : Fin d) (x : Window d) :
    allAt i (count A) x % 4 = 2 * (field A i x % 2) := by
  have eq : total A (vol (put x i none)) =
      sum3 (fun v => total A (vol (put x i (some v)))) := by
    simp only [sum3,←total_plus]
    apply congrArg (total A);funext b
    obtain ⟨u,w⟩ := factor x b i
    simp only [w,overlap,Nat.add_mul]
  have h := FlareCut.evenTotal p (put x i none)
  have a (u) := mod4 A (put x i u)
  have := a none;have := a (some 0);have := a (some 1);have := a (some 2)
  have := line_carry A x i
  simp only [allAt,sum4,sum3] at *
  omega

theorem origin (h : count A x=0) (t : CometCore.bit A x ≠ 0) :
    ∃ j, axis x j = none ∧ field A j x % 2=1 := by
  apply Classical.byContradiction;intro no
  have e : carry A x=0 := by
    have z (j) : term A x j % 2 = (0:Nat)%2 := by
      unfold term;split
      · next a =>
        have : field A j x % 2 ≠ 1 := fun u => no ⟨j,a,u⟩
        omega
      rfl
    have := mod_sum (g:=fun _ => 0) z
    rw [sumI_zero] at this;exact this
  have := mod4 A x
  unfold CometCore.bit at t;omega

theorem missing (p : FlareCut.Balanced A) (f : field A i x % 2=1)
    (z : count A (put x i none) = 0) (v : Fin 3) :
    ∃ b ∈ carriers A i x, axis b i = .omitOne v := by
  have q := lineMod p i x
  rw [carrier_sum,f] at q
  have u := even p (put x i (some v))
  rw [profile] at u
  apply Classical.byContradiction;intro no
  have bound : total (carriers A i x) (fun _ => 1) ≤
      total (carriers A i x) (fun b => edge (axis b i) (some v)) := by
    apply total_le;intro b m
    have y := Carrier.side z m
    have h : axis b i ≠ .omitOne v := fun a => no ⟨b,m,a⟩
    cases a : axis b i <;> simp [a,edge,isPair,overlap,Side.hit] at * <;> grind
  have high : total (carriers A i x) (fun b => edge (axis b i) (some v)) ≤
      total (carriers A i x) (fun _ => 1) := total_le _ _ _ fun b _ => by unfold edge;omega
  rw [total_const] at bound high;omega

theorem witnesses (p : FlareCut.Balanced A) (f : field A i x % 2=1)
    (z : count A (put x i none) = 0) (a : axis x i ≠ none) :
    ∃ b ∈ atPoint A x, ∃ c ∈ atPoint A x, axis b i ≠ axis c i := by
  obtain ⟨j,h⟩ : ∃ j, axis x i=some j := by cases y : axis x i with | none => contradiction | some v => exact ⟨v,rfl⟩
  obtain ⟨r,s,k⟩ : ∃ r s : Fin 3, r≠s ∧ r≠j ∧ s≠j :=
    (by decide : ∀ v : Fin 3, ∃ r s : Fin 3, r≠s ∧ r≠v ∧ s≠v) j
  have m {b v} (g : b ∈ carriers A i x) (e : axis b i=.omitOne v)
      (t : v≠j) : b ∈ atPoint A x := by
    refine Carrier.marked.mpr ⟨(List.mem_filter.mp g).1,?_⟩
    have := in_line (List.mem_filter.mp g).2 (axis x i)
    rw [put_back,h,e] at this
    simpa [edge,overlap,Side.hit,t,Ne.symm t] using this
  obtain ⟨b,u,g⟩ := missing p f z r
  obtain ⟨c,v,l⟩ := missing p f z s
  exact ⟨b,m u g k.2.1,c,m v l k.2.2,by simp [g,l,k.1]⟩

end Ternary.Quartz
