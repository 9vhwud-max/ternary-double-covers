import Ternary.FlareFluxCount
import Ternary.FlareAccount

/-! Combining the overlap bound with directional pricing: masks
are charged only for singleton sides along the two axes. -/
namespace Ternary.FlareFlux
open Lower Chart SupportCode CometInd CometCore DawnMix EmberPattern EmberLedger Active Active.Refine Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat}

variable {A S M : List (Box (d+3))}

theorem linePrice (U : Panel d) (x : Window d) (le : Legal U) :
    Flare.lines (tx U x) ≤ cube (near U (lit x)) + grid (far U (lit x)) ∧
    Flare.odds (tx U x) ≤ 2*grid (far U (lit x)) := by
  have b (j k) : axis (tx U x) j k%2 = 0 := by
    have y := transfer (a:=fun t => tri (fun i => tally (U i j k) t))
      (b:=fun _ => 0) x (le.2 j k)
    have t : mass x (fun _ => 0) = 0 := by simpa using mass_mul x 0 (fun _ => 1)
    simp only [tri,mass_add,t] at y
    exact y
  have t (j k) : axis (tx U x) j k / 2 % 2 ≤
      axis (near U (lit x)) j k + far U (lit x) j k ∧
      axis (parity (tx U x)) j k ≤ 2*far U (lit x) j k :=
    priceLine x (along U j k) (le.2 j k) (fun i => le.1 i j k)
  have c (j k) : fuel (axis (tx U x) j k) ≤
      axis (near U (lit x)) j k + far U (lit x) j k := by
    have := b j k;have := (t j k).1
    unfold fuel;split <;> omega
  have u := gridMono c
  rw [gridAdd,axisSum] at u
  have y := gridMono fun j k => (t j k).2
  rw [axisSum,gridScale] at y
  exact ⟨u,y⟩

def fringe (U : Panel d) (x : Window d) :=
  grid (far U (lit x)) + grid (far (rotate U) (lit x))

def tender (U : Panel d) (x : Window d) :=
  2*cube (near U (lit x)) + fringe U x + min (fringe U x) (cube (seen U x))

theorem graphNorm (U : Panel d) (x : Window d) (le : Legal U) (re : Legal (rotate U)) :
    Flare.norm (tx U x) ≤ tender U x := by
  have a := linePrice U x le
  have b := linePrice _ x re
  have y : cube (near (rotate U) (lit x)) = cube (near U (lit x)) := flipped (near U (lit x))
  have z : Flare.odds (tx (rotate U) x) = Flare.odds (tx U x) := flipped (parity (tx U x))
  rw [y,z] at b
  have t : tx (rotate U) x = EmberPattern.flip (tx U x) := rfl
  rw [t] at b
  have s : Flare.odds (tx U x) ≤ cube (seen U x) := by
    apply monotone;intro i j k
    unfold tx seen
    rw [mass_tally]
    have e : Active.count (U i j k) x % 2 = total (U i j k) (vol x) % 2 :=
      totalMod _ _
    omega
  unfold tender fringe Flare.norm;omega

theorem trEq (S : List (Box (d+3))) (x : Window d) : tr S x = tx (panel S) x := by
  funext i j k
  rw [projectedTrace,tx,funext (sliced S i j k)]

theorem normPrice (h : Mixed (A++S) M) (p : Pairs A) (x : Window d) :
    Flare.norm (Flare.residue EmberPattern.first second EmberPattern.third S M x) ≤
      tender (panel S) x + Flare.due EmberPattern.first second EmberPattern.third [] M x := by
  have r : Flare.residue EmberPattern.first second EmberPattern.third S M x =
      fun i j k => tr S x i j k +
        Flare.residue EmberPattern.first second EmberPattern.third [] M x i j k := by
    funext i j k;simp [Flare.residue,tr,arr]
  rw [r,trEq]
  exact Nat.le_trans (Flare.sub _ _)
    (Nat.add_le_add (graphNorm _ _ (laws h p).1 (laws h p).2) (Flare.normSum _ _ _ [] M x))

theorem fringeTotal (S : List (Box (d+3))) :
    census 1 1 (fringe (panel S)) = 2^d*adjacent S := by
  unfold fringe adjacent;rw [census_add,acrossTotal,acrossTotal,Nat.mul_add]

noncomputable def units (S : List (Box (d+3))) :=
  2*links S + adjacent S + min (adjacent S) (DawnMix.cost S)

theorem tenderTotal (S : List (Box (d+3))) :
    census 1 1 (tender (panel S)) ≤ 2^d * units S := by
  have a := census_mono 1 1 (fun x => Nat.min_le_left
    (fringe (panel S) x) (cube (seen (panel S) x)))
  have b := census_mono 1 1 (fun x => Nat.min_le_right
    (fringe (panel S) x) (cube (seen (panel S) x)))
  rw [fringeTotal] at a
  rw [seenTotal] at b
  unfold tender units
  rw [census_add,census_add,census_mul,nearTotal,fringeTotal,Nat.mul_add,Nat.mul_add,
    Nat.mul_left_comm (2^d) 2]
  apply Nat.add_le_add_left
  rcases Nat.le_total (adjacent S) (DawnMix.cost S) with q|q
  · rw [Nat.min_eq_left q];exact a
  rw [Nat.min_eq_right q];exact b

end Ternary.FlareFlux
