import Ternary.EmberJoint
import Ternary.EmberAxisComplement

/-! Half-mass parity and signed cancellation, without a multiplicity cap. -/
namespace Ternary.FlareCut
open Active Active.Refine Lower Chart SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
open DawnMix EmberPattern EmberLedger
open scoped Classical
set_option maxHeartbeats 2000000
variable {d : Nat} {L A B : List (Box d)}

def Balanced (L : List (Box d)) := ∀ t, tally L t % 2 = 0

theorem congruent (x : Window d) {f g : Point d → Nat} {r : Nat}
    (h : ∀ t, f t % r = g t % r) : mass x f % r = mass x g % r := by
  induction d with
  | zero => exact h ()
  | succ n ih =>
    cases a : x.1 with
    | some i => rw [mass,mass,a]; exact ih _ fun t => h (i,t)
    | none =>
      have v (i : Fin 3) : mass x.2 (fun t => f (i,t)) % r =
          mass x.2 (fun t => g (i,t)) % r := ih _ fun t => h (i,t)
      rw [mass,mass,a]
      have w {a b c d e f : Nat} (u : a%r=b%r) (v : c%r=d%r) (w : e%r=f%r) :
          (a+c+e)%r=(b+d+f)%r := by
        rw [Nat.add_mod, Nat.add_mod a c, u,v,w, ← Nat.add_mod b d, ← Nat.add_mod]
      exact w (v 0) (v 1) (v 2)

theorem vanishes (x : Window d) {f : Point d → Nat} {r : Nat}
    (h : ∀ t, f t % r = 0) : mass x f % r = 0 := by
  have a := congruent x (f:=f) (g:=fun _ => 0) (r:=r) (fun t => by simp [h])
  rw [show mass x (fun _ => 0) = 0 by simpa using mass_mul x 0 (fun _ => 1)] at a
  simpa using a

def incidences (A : List (Box d)) (t : Point d) := duos A (fun b c => inter b c t)

theorem square (A : List (Box d)) (t : Point d) :
    2*incidences A t + tally A t = tally A t * tally A t := by
  unfold incidences
  induction A with
  | nil => simp [tally,duos]
  | cons b A ih =>
    have u : tally (b::A) t = hit b t + tally A t := by simp [tally]
    have v : total A (fun c => inter b c t) = hit b t * tally A t := by
      unfold inter;rw [total_scale];rfl
    rw [duos,u,v]
    rcases hitBit b t with e|e <;> rw [e] <;> grind

theorem rows (A : List (Box d)) (b : Box d) (x : Window d) :
    mass x (fun t => total A (fun c => inter b c t)) = total A (trace x b) := by
  induction A with
  | nil => simpa using mass_mul x 0 (fun _ => 1)
  | cons c A ih => simp only [total_cons,mass_add,ih,trace]

theorem precount (A : List (Box d)) (x : Window d) :
    mass x (incidences A) = duos A (trace x) := by
  unfold incidences
  induction A with
  | nil => simpa [duos] using mass_mul x 0 (fun _ => 1)
  | cons c A ih => simp only [duos,mass_add,rows,ih]

theorem recode (A : List (Box d)) (x : Window d) :
    (2*duos A (lit x) + total A (vol x)) % 4 =
      mass x (fun t => tally A t % 2) % 4 := by
  have q (t : Point d) : (2*incidences A t + tally A t) % 4 = tally A t % 2 % 4 := by
    rw [square,Nat.mul_mod]
    generalize tally A t = u
    have z : u%4=0 ∨ u%4=1 ∨ u%4=2 ∨ u%4=3 := by omega
    rcases z with z|z|z|z <;> rw [z] <;> omega
  have v := congruent x q
  rw [mass_add,mass_mul,precount,mass_tally] at v
  have := pairMod A x
  omega

theorem signedRule (h : ∀ t, tally A t % 2 = tally B t % 2) (x : Window d) :
    total A (vol x) % 4 =
      (total B (vol x)+2*(duos A (lit x)+duos B (lit x))) % 4 := by
  have a := recode A x
  rw [funext h,←recode B x] at a;omega

theorem evenTotal (h : Balanced L) (x : Window d) : total L (vol x) % 2 = 0 := by
  rw [←mass_tally];exact vanishes x h

theorem parityEdge (h : Balanced L) (x : Window d) :
    duos L (lit x) % 2 = bit L x := by
  have u := signedRule (A:=L) (B:=[]) (fun t => by rw [h];rfl) x
  simp only [total_nil,duos] at u
  unfold bit;omega

theorem parityRow (h : Balanced L) (x : Window d) (b : Box d) :
    total L (lit x b) % 2 = 0 := by
  have u : total L (lit x b) % 2 = total L (trace x b) % 2 := totalMod L (trace x b)
  rw [u,←rows];apply vanishes
  intro t;unfold inter;rw [total_scale]
  change hit b t * tally L t % 2 = 0
  rw [Nat.mul_mod,h t];simp

private theorem present (x : Window d) (u : duos L (lit x) ≠ 0) :
    ∃ b ∈ L, ∃ c ∈ L, lit x b c ≠ 0 := by
  induction L with
  | nil => simp [duos] at u
  | cons b T ih =>
    rw [duos] at u
    by_cases a : total T (lit x b) = 0
    · obtain ⟨v,m,w,n,q⟩ := ih (by omega)
      exact ⟨v,List.mem_cons_of_mem _ m,w,List.mem_cons_of_mem _ n,q⟩
    obtain ⟨v,m,q⟩ := witness a
    exact ⟨b,List.mem_cons_self ..,v,List.mem_cons_of_mem _ m,q⟩

theorem marked (h : Balanced L) (x : Window d) :
    3 * bit L x ≤ count L x + duos L (lit x) := by
  have a := parityEdge h x
  by_cases e : duos L (lit x) = 1
  · obtain ⟨b,m,c,n,q⟩ := present x (L:=L) (by omega)
    have k : oddHit x b ≤ count L x := member (oddHit x) m
    have u := member (lit x b) n
    have v := incident m x
    have w := parityRow h x b
    have z : count L x % 2 = 0 := (totalMod L (vol x)).trans (evenTotal h x)
    unfold oddHit at k v
    omega
  omega

theorem densityEven (h : Balanced L) :
    3*CometCore.weight L ≤ 2^d*(L.length + CometInd.edges L) := by
  have a := census_mono 1 1 (marked h)
  rw [census_mul,census_add,census_count,liveCount] at a
  rw [Nat.mul_add]
  exact a

theorem graphEven (h : Balanced L) :
    Pays (tally L) (2*(L.length + CometInd.edges L)) := by
  have a : EmberLedger.charge (tally L) = bit L := by
    funext x;rw [EmberLedger.charge,mass_tally,bit]
    have := evenTotal h x
    unfold fuel;split <;> omega
  have y := densityEven h
  rw [Pays,a,Nat.mul_left_comm (2^d)]
  unfold CometCore.weight at y;omega

end Ternary.FlareCut
