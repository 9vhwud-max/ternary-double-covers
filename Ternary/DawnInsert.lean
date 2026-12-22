import Ternary.DawnOpen
import Ternary.Lift

/-! Replacing one occurrence by a partial cover. The double point
regions are disjoint, but equality for bills also needs *trace*
disjointness. The latter is an extra hypothesis on the inserted list. -/
namespace Ternary.Dawn
open Lower Cycle CometCore SupportCode Lift
set_option maxHeartbeats 2000000
variable {r j : Nat}

private theorem plusE {a b c d : Nat} (h : a = b) (g : c = d) : a+c = b+d := by rw [h,g]

def windowPair (r : Nat) : (j : Nat) → Window (r+j) → Window j × Window r
  | 0, x => ((),x)
  | j+1, x => ((x.1,(windowPair r j x.2).1),(windowPair r j x.2).2)

theorem massPair (x : Window (r+j)) (f : Point j → Nat) (g : Point r → Nat) :
    mass x (fun t => f (splitPoint r j t).1 * g (splitPoint r j t).2) =
      mass (windowPair r j x).1 f * mass (windowPair r j x).2 g := by
  induction j with
  | zero => exact mass_mul x (f ()) g
  | succ j ih =>
    obtain ⟨s,y⟩ := x
    cases s with
    | none =>
      have a (i : Fin 3) := ih y (fun z => f (i,z))
      simp only [mass,windowPair,splitPoint,Nat.add_mul]
      exact plusE (plusE (a 0) (a 1)) (a 2)
    | some i => exact ih y (fun z => f (i,z))

theorem censusPair (f : Window j → Nat) (g : Window r → Nat) :
    census 1 1 (d:=r+j) (fun x => f (windowPair r j x).1 * g (windowPair r j x).2) =
      census 1 1 f * census 1 1 g := by
  induction j with
  | zero => exact census_mul 1 1 (f ()) g
  | succ j ih =>
    conv => rhs; lhs; rw [census]
    rw [census]
    simp only [windowPair,Nat.one_mul,census_add,Nat.add_mul]
    have a (s : Cut) := ih (fun z => f (s,z))
    exact plusE (a none)
      (plusE (plusE (a (some 0)) (a (some 1))) (a (some 2)))

def insert (G : List (Box j)) (v : Box j) (b : Box r) (L : List (Box r)) :=
  tensor G [b] ++ tensor [v] L

theorem insertLen (G : List (Box j)) (v : Box j) (b : Box r) (L : List (Box r)) :
    (insert G v b L).length = G.length + L.length := by
  simp [insert,len_tensor]

variable {G : List (Box j)} {v : Box j} {b : Box r} {L V : List (Box r)}

theorem insertTally (h : Rooted G [v]) (b : Box r) (L : List (Box r)) (t : Point (r+j)) :
    tally (insert G v b L) t =
      2*(inner G (splitPoint r j t).1 * hit b (splitPoint r j t).2) +
      hit v (splitPoint r j t).1 * tally (b::L) (splitPoint r j t).2 := by
  have p (y) : tally G y = 2*inner G y + hit v y := by
    have e := h.odd y
    rw [show tally [v] y = hit v y by simp [tally]] at e
    unfold inner;omega
  have a (x) : tally (b::L) x = hit b x + tally L x := by simp [tally]
  rw [insert,count_join,count_tensor,count_tensor,p,a]
  simp only [show tally [v] = hit v by funext x; simp [tally],
    show tally [b] = hit b by funext x; simp [tally]]
  grind

theorem insertRooted (h : Rooted G [v]) (a : Rooted (b::L) V) :
    Rooted (insert G v b L) (tensor [v] V) := by
  have p (x) : inner G x + hit v x ≤ 1 := by
    have u := h.odd x;have := h.hits x
    rw [show tally [v] x = hit v x by simp [tally]] at u
    unfold inner;omega
  refine ⟨by simpa [len_tensor] using a.width,fun t => ?_,fun t => ?_⟩
  · rw [insertTally h]
    have u := p (splitPoint r j t).1
    have y := a.hits (splitPoint r j t).2
    rcases hitBit v (splitPoint r j t).1 with e|e <;>
      rcases hitBit b (splitPoint r j t).2 with w|w <;> simp [e,w] at * <;> omega
  · rw [insertTally h,count_tensor,show tally [v] = hit v by funext x; simp [tally]]
    have y := a.odd (splitPoint r j t).2
    rcases hitBit v (splitPoint r j t).1 with e|e <;> simp [e] <;> omega

theorem insertInner (h : Rooted G [v]) (t : Point (r+j)) :
    inner (insert G v b L) t =
      inner G (splitPoint r j t).1 * hit b (splitPoint r j t).2 +
      hit v (splitPoint r j t).1 * inner (b::L) (splitPoint r j t).2 := by
  unfold inner
  rw [insertTally h];unfold inner
  rcases hitBit v (splitPoint r j t).1 with e|e <;> simp [e] <;> omega

def Apart (G : List (Box j)) (v : Box j) :=
  ∀ x : Window j, load G x + oddHit x v ≤ 1

theorem apartCycle (n : Nat) : Apart (openCycle n) (root n) := by
  intro x;rw [disjoint];unfold load;omega

private theorem modPair (a b : Nat) : a*b%2 = (a%2)*(b%2) := by
  rw [Nat.mul_mod]
  rcases (show a%2=0 ∨ a%2=1 by omega) with e|e <;> rw [e] <;> simp

theorem traceExact (h : Rooted G [v]) (p : Apart G v) (b : Box r)
    (L : List (Box r)) (x : Window (r+j)) :
    load (insert G v b L) x =
      load G (windowPair r j x).1 * oddHit (windowPair r j x).2 b +
      oddHit (windowPair r j x).1 v * load (b::L) (windowPair r j x).2 := by
  have a := p (windowPair r j x).1
  unfold load oddHit at *
  rw [funext (insertInner (b:=b) (L:=L) h),mass_add,massPair x (inner G) (hit b),
    massPair x (hit v) (inner (b::L)),mass_hit,mass_hit,Nat.add_mod,modPair,
    modPair (vol _ v)]
  rcases (show mass (windowPair r j x).1 (inner G) % 2 = 0 ∨
      vol (windowPair r j x).1 v % 2 = 0 by omega) with e|e <;> simp [e] <;> apply modPair

theorem insertBill (h : Rooted G [v]) (p : Apart G v) (b : Box r) (L : List (Box r)) :
    bill (insert G v b L) = bill G * 2^r + 2^j * bill (b::L) := by
  rw [bill,funext (traceExact h p b L),census_add,
    censusPair (load G) (fun x => oddHit x b),censusPair (fun x => oddHit x v) (load (b::L)),
    odd_count,odd_count];rfl

end Ternary.Dawn
