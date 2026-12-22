import Ternary.KiteFaceCold
import Ternary.KiteHub

namespace Ternary.KiteFace
open Lower Chart DawnMix HaloAxis SupportCode Beacon CometInd
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2600000
variable {d : Nat} {A M X Y : List (Box (d+1))}

def hue (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :=
  A.filter (fun b => axis b i == .omitOne v)

def score (A : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :=
  total A (fun b => traceAt i x b)

theorem counts3 (i : Fin (d+1)) (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v)
    (v : Fin 3) (x : Window d) :
    score A i x = score (hue A i v) i x + total (restrictList A i v) (vol x) ∧
    total A (vol (star i x)) = 2*score A i x := by
  induction A with
  | nil => simp [hue,score,restrict_total]
  | cons b A ih =>
    obtain ⟨g,k⟩ := ih (fun a m => all a (List.mem_cons_of_mem _ m))
    obtain ⟨u,e⟩ := all b List.mem_cons_self
    have w : size (axis b i)=2 := by rw [e];clear e;revert u;decide
    constructor
    · by_cases a : v=u
      · subst u
        simp [score,hue,restrict_total,e,Side.hit] at g ⊢;omega
      simp [score,hue,restrict_total,e,Side.hit,a,Ne.symm a,traceAt] at g ⊢
      omega
    rw [total_cons,free,w,k];simp only [score,total_cons,traceAt,Nat.mul_add]

theorem hueOdd (h : Mixed A M) (i : Fin (d+1)) (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v)
    (v : Fin 3) (x : Window d) :
    (K (hue A i v) i x + R M i x)%2 = 1 := by
  have a := counts3 i all v x
  have p := marked h (star i x)
  have q : (total (restrictList A i v) (vol x) + 2*total (restrictList M i v) (vol x)) % 4 = 2 := by
    have q := sliceMixed h i v;unfold Mixed at q
    rw [←mass_tally,←mass_tally,←mass_mul,←mass_add,funext q,mass_two]
  have k : K (hue A i v) i x %2 = score (hue A i v) i x %2 :=
    totalMod _ _
  have z : R M i x %2 = total M (vol (star i x)) %2 := by rw [←marks];exact totalMod _ _
  omega

private theorem strict {n : Nat} {f g : Window n → Nat} (a : ∀ x, f x ≤ g x)
    (t : Window n) (b : f t < g t) : census 1 1 f < census 1 1 g := by
  induction n with
  | zero => cases t;exact b
  | succ n ih =>
    rw [census,census]
    apply ih _ t.2
    · obtain ⟨u,t⟩ := t
      dsimp only
      have := a (none,t);have := a (some 0,t);have := a (some 1,t);have := a (some 2,t)
      cases u with
      | none => omega
      | some v =>
        rcases (show ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 by decide) v with rfl|rfl|rfl <;> omega
    · intro x;have := a (none,x);have := a (some 0,x);have := a (some 1,x);have := a (some 2,x);omega

theorem width (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length+M.length < 2^(d+1))
    (i : Fin (d+1)) (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v) (v : Fin 3) :
    2 ≤ (hue A i v).length ∧
    ((hue A i v).length=2 → ∀ x, K (hue A i v) i x ≤ 1) := by
  have q (x) : 1 ≤ K (hue A i v) i x + R M i x := by have := hueOdd h i all v x;omega
  have u := census_mono 1 1 q
  have b := lo i
  rw [Nat.pow_succ] at bad
  have z : total M (HaloAxis.flag i) + 2 ≤ 2^d := by omega
  have eq : census 1 1 (fun _ : Window d => 1) = 2^d * 2^d := by
    rw [census_const,Nat.one_mul,←Nat.mul_pow]
  rw [eq,census_add,(counts _ _).1,(counts _ _).2,←Nat.mul_add] at u
  have := Nat.le_of_mul_le_mul_left u (Nat.two_pow_pos d)
  refine ⟨by omega,?_⟩
  intro two x
  apply Nat.le_of_not_gt;intro gt
  have l := strict q x (show 1 < K (hue A i v) i x + R M i x by omega)
  rw [eq,census_add,(counts _ _).1,(counts _ _).2,←Nat.mul_add] at l
  have := Nat.lt_of_mul_lt_mul_left l;omega

end Ternary.KiteFace
