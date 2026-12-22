import Ternary.HaloLine
import Ternary.Slice

/-! A single-axis estimate at every projection. Neither list needs a
common pair side. -/
namespace Ternary.HaloAxis
open Lower Chart DawnMix EmberPattern FlarePick SupportCode Halo
set_option maxHeartbeats 3000000

section
variable {α : Type} {A M : List α} {u v w : α → Side} {m : α → Nat}

/-- The proof of Halo.line only uses the three equations on this line;
the two dummy coordinates have no equations off that line. -/
private theorem fixedLine (j k : I)
    (h : ∀ i : I, (arr A u v w m i j k+2*arr M u v w m i j k)%4=2) :
    (marks A v w m j k + lineVal M u v w m j k + z A u v w m j k)%2 = 1 ∧
    lineVal A u v w m j k % 2 = 0 ∧
    6 ≤ 2*marks A v w m j k + lineVal A u v w m j k +
      6*lineVal M u v w m j k + 6*z A u v w m j k := by
  have a := count A u v w m j k
  have e := lineMod M u v w m j k
  have f := incMod A v w m j k
  have g := count A u v w (fun b => m b%2) j k
  change _ + lineVal A u v w m j k = 2*marks A v w m j k at g
  have := entry A u v w m 0 j k
  have := entry A u v w m 1 j k
  have := entry A u v w m 2 j k
  have := h 0;have := h 1;have := h 2
  have d : (marks A v w m j k + lineVal M u v w m j k + z A u v w m j k)%2 = 1 := by
    unfold z
    simp only [tri] at *
    omega
  have r := lineMod A u v w m j k
  have l : lineVal A u v w m j k %2 = 0 := by simp only [tri] at *;omega
  refine ⟨d,l,?_⟩
  have e0 (i : I) : arr A u v w (fun b => m b%2) i j k %2 = 0 := by
    rw [←(entry A u v w m i j k).1]
    have := h i;omega
  have t0 := e0 0;have t1 := e0 1;have t2 := e0 2
  clear a e f r e0 h
  simp only [tri] at g
  by_cases y : marks A v w m j k = 1 <;> omega

end

variable {d : Nat} {A M : List (Box (d+1))}

theorem sliceMixed (h : Mixed A M) (i : Fin (d+1)) (v : I) :
    Mixed (restrictList A i v) (restrictList M i v) := by
  have ext {n : Nat} (x : Box (n+1)) (p : Point n) (j : Fin (n+1)) (v : I) :
      hit x (extendAt p j v) = (axis x j).hit v * hit (shrink x j) p := by
    induction n with
    | zero => rw [show j = 0 by omega];rfl
    | succ n ih =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        change x.1.hit p.1 * hit x.2 (extendAt p.2 j v) =
          (axis x.2 j).hit v * (x.1.hit p.1 * hit (shrink x.2 j) p.2)
        rw [ih,Nat.mul_left_comm]
  have res (v : I) : Mixed (restrictList A i v) (restrictList M i v) := by
    intro t
    change total (restrictList A i v) (fun b => hit b t) +
      2*total (restrictList M i v) (fun b => hit b t) = 2
    simp only [restrict_total,←ext]
    exact h (extendAt t i v)
  exact res v

def traceAt (i : Fin (d+1)) (x : Window d) (b : Box (d+1)) := vol x (shrink b i)
def flag (i : Fin (d+1)) (b : Box (d+1)) := 2-size (axis b i)
def K (A : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :=
  total A (fun b => traceAt i x b % 2)
def R (A : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :=
  total A (fun b => flag i b * (traceAt i x b % 2))
def S (A : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :=
  total A (fun b => flag i b * traceAt i x b)
def blocked (A : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :=
  if R A i x = 0 ∧ S A i x % 4 = 2 then 1 else 0

theorem localPrice (h : Mixed A M) (i : Fin (d+1)) (x : Window d) :
    R A i x % 2 = 0 ∧
    6 ≤ 2*K A i x + R A i x + 6*R M i x + 6*blocked A i x := by
  let v : Box (d+1) → Side := fun _ => .one 0
  let u := fun b : Box (d+1) => axis b i
  have e (L : List (Box (d+1))) (j : I) :
      arr L u v v (traceAt i x) j 0 0 = mass x (tally (restrictList L i j)) := by
    rw [mass_tally,restrict_total]
    simp [arr,u,v,Side.hit,traceAt]
  have w (j : I) :
      (arr A u v v (traceAt i x) j 0 0 + 2*arr M u v v (traceAt i x) j 0 0)%4=2 := by
    rw [e,e,←mass_mul,←mass_add]
    have m := sliceMixed h i j
    unfold Mixed at m
    rw [funext m,mass_two]
  have a := fixedLine 0 0 w
  have c := (entry A u v v (traceAt i x) 0 0 0).2.2
  have p := Halo.half A u v v (traceAt i x) 0 0
  simp only [marks,inc,lineVal,z,raw,v,u,Side.hit,ite_true,Nat.one_mul,Nat.mul_one] at a c p
  unfold blocked K R S flag
  split <;> omega

end Ternary.HaloAxis
