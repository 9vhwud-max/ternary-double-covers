import Ternary.FlareFluxGrid
import Ternary.FlareFluxLine
namespace Ternary.FlareFlux
open Lower Chart SupportCode CometInd CometCore DawnMix EmberPattern EmberLedger Active Active.Refine Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat}

abbrev Panel (d : Nat) := I → I → I → List (Box d)

def along (U : Panel d) (j k : I) : Triple d := fun i => U i j k
def tx (U : Panel d) (x : Window d) : Array3 := fun i j k => mass x (tally (U i j k))
def far (U : Panel d) (f : Kernel d) : Lines := fun j k => across (along U j k) f
def near (U : Panel d) (f : Kernel d) : Array3 := fun i j k => duos (U i j k) f
def seen (V : Panel d) (x : Window d) : Array3 := fun i j k => Active.count (V i j k) x
def rotate (U : Panel d) : Panel d := fun j i k => U i j k

def Legal (U : Panel d) :=
  (∀ i j k t, tally (U i j k) t ≤ 2) ∧
  ∀ j k t, tri (fun i => tally (U i j k) t)%2 = 0

theorem gridMono {f g : Lines} (a : ∀ j k, f j k ≤ g j k) :
    grid f ≤ grid g := by
  have h {f g : I → Nat} (e : ∀ i, f i ≤ g i) : tri f ≤ tri g :=
    Nat.add_le_add (Nat.add_le_add (e 0) (e 1)) (e 2)
  exact h fun i => h (a i)

theorem gridAdd (f g : Lines) :
    grid (fun j k => f j k + g j k) = grid f + grid g := by
  simp only [grid,tri];omega

theorem gridScale (r : Nat) (f : Lines) :
    grid (fun j k => r*f j k) = r*grid f := by
  simp only [grid,tri,Nat.mul_add]

theorem axisSum (F : Array3) : grid (axis F) = cube F := planes F

theorem orientation (X : Array3) (U V : Panel d) (x : Window d) (le : Legal U)
    (h : ∀ i j k, (X i j k + tx U x i j k + 2*tx V x i j k)%4 = 2)
    (a : ∀ j k, axis X j k%2 = 0) :
    ∃ B : Lines, (∀ j k, (axis X j k+2*B j k)%4=2) ∧
      grid B ≤ cube (near U (lit x)) + cube (seen V x) + grid (far U (lit x)) ∧
      cube (parity X) ≤ 2*grid (far U (lit x)) := by
  let B : Lines := fun j k => (axis (tx U x) j k/2 + axis (tx V x) j k)%2
  have sum (j k) : (axis X j k+2*B j k)%4=2 := by
    have := h 0 j k;have := h 1 j k;have := h 2 j k;have := a j k
    simp only [B,axis,tri] at *;omega
  have t (j k) : axis (tx U x) j k / 2 % 2 ≤
      axis (near U (lit x)) j k + far U (lit x) j k ∧
      axis (parity (tx U x)) j k ≤ 2*far U (lit x) j k :=
    priceLine x (along U j k) (le.2 j k) (fun i => le.1 i j k)
  have z (i j k) : tx V x i j k%2 = seen V x i j k % 2 := by
    unfold tx seen;rw [mass_tally];exact (totalMod _ _).symm
  have b (j k) : B j k ≤ axis (near U (lit x)) j k + axis (seen V x) j k + far U (lit x) j k := by
    have u : axis (tx V x) j k % 2 = axis (seen V x) j k % 2 := by
      have := z 0 j k;have := z 1 j k;have := z 2 j k
      simp only [axis,tri];omega
    have := (t j k).1
    unfold B;omega
  have p : parity X = parity (tx U x) := by
    funext i j k;unfold parity;have := h i j k;omega
  have c := gridMono b
  rw [gridAdd,gridAdd,axisSum,axisSum] at c
  have y := gridMono fun j k => (t j k).2
  rw [axisSum,gridScale] at y
  exact ⟨B,sum,c,by rw [p];exact y⟩

theorem twoAxes {α : Type} {L : List α} {u v w : α → Side} {m : α → Nat}
    (h : wide L u) (p : wide L v) (q : wide L w)
    (U V : Panel d) (x : Window d) (le : Legal U) (re : Legal (rotate U))
    (a : ∀ i j k, (arr L u v w m i j k + tx U x i j k + 2*tx V x i j k)%4 = 2) :
    9 ≤ marked L m + cube (near U (lit x)) + cube (seen V x)
       + grid (far U (lit x)) + grid (far (rotate U) (lit x)) := by
  obtain ⟨B,b,c,r⟩ := orientation _ U V x le a (evenLine L u v w m h)
  have a' : ∀ i j k, (arr L v u w m i j k + tx (rotate U) x i j k +
      2 * tx (rotate V) x i j k)%4 = 2 := by
    rw [transpose];exact fun i j k => a j i k
  obtain ⟨C,b',c',r'⟩ := orientation _ _ _ _ re a' (evenLine L v u w m p)
  have y : cube (near (rotate U) (lit x)) = cube (near U (lit x)) :=
    flipped (near U (lit x))
  have z : cube (seen (rotate V) x) = cube (seen V x) := flipped (seen V x)
  rw [y,z] at c'
  have g : cube (parity (arr L v u w m)) = cube (parity (arr L u v w m)) := by
    rw [transpose];exact flipped (parity _)
  rw [g] at r'
  by_cases e : ∀ i j k, arr L u v w m i j k%2=0
  · have := evenGrid h p q b b' e;omega
  obtain ⟨i,j,k,t⟩ : ∃ i j k, arr L u v w m i j k%2=1 := by
    apply Classical.byContradiction;intro n
    exact e (fun i j k => by have y : arr L u v w m i j k%2 ≠ 1 := fun f => n ⟨i,j,k,f⟩;omega)
  obtain ⟨a1,a2,a3⟩ := evenLines (m:=m) h p q
  have z1 : 8 ≤ cube (parity (arr L u v w m)) := minimum _ a1 a2 a3 i j k t
  have := occupied t
  omega

end Ternary.FlareFlux
