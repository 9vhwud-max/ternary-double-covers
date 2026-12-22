import Ternary.Mint

/-! A free letter at a pair coordinate is paid by three real cross-hue
pairs marked together on the projected window. -/
namespace Ternary.NovaPoint
open Lower Chart CometCore HaloAxis KiteFace Beacon SupportCode CometInd
open Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2500000
variable {d : Nat} {A : List (Box (d+1))}

def lights (i : Fin (d+1)) (x : Window d) (b c : Box (d+1)) :=
  if axis b i = axis c i then 0 else oddHit x (shrink b i)*oddHit x (shrink c i)

private theorem row (L : List (Box (d+1))) {b : Box (d+1)}
    (i : Fin (d+1)) (x : Window d) {v : Fin 3} (u : axis b i = .omitOne v) :
    total L (lights i x b) + oddHit x (shrink b i)*K (hue L i v) i x =
      oddHit x (shrink b i)*K L i x := by
  induction L with
  | nil => simp [K,hue]
  | cons c L ih =>
    by_cases e : axis c i = .omitOne v <;>
      simp [lights,K,hue,u,e,Ne.symm,traceAt,oddHit,Nat.mul_add] at ih ⊢ <;> omega

private def score3 (L : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) (v : Fin 3) :=
  K (hue L i v) i x

private theorem cross (i : Fin (d+1)) (x : Window d) (p : ∀ b ∈ A, ∃ v, axis b i=.omitOne v) :
    let m := score3 A i x
    duos A (lights i x) = m 0*m 1 + m 0*m 2 + m 1*m 2 := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have a := fun c m => p c (List.mem_cons_of_mem b m)
    specialize ih a
    have y : K A i x = score3 A i x 0 + score3 A i x 1 + score3 A i x 2 :=
      divide i a (fun b => traceAt i x b%2)
    obtain ⟨v,e⟩ := p b List.mem_cons_self
    have q := row A i x e
    rw [y] at q
    have t (j) : score3 (b::A) i x j =
        (if v=j then oddHit x (shrink b i) else 0) + score3 A i x j := by
      by_cases k : v=j
      · subst j;simp [score3,hue,e,K,traceAt,oddHit]
      simp [score3,hue,e,K,k]
    change _ + _*score3 A i x v = _ at q
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
      simp only [duos,t] <;> simp <;> grind

theorem charge (p : ∀ t, tally A t % 2 = 0) (i : Fin (d+1))
    (a : ∀ b ∈ A, ∃ v, axis b i=.omitOne v) (x : Window d) :
    3*bit A (KiteFace.star i x) ≤ duos A (lights i x) := by
  have t (v) : bit A (KiteFace.star i x) ≤ score3 A i x v := by
    have k : score3 A i x v %2 = score (hue A i v) i x %2 := totalMod _ _
    have u := FlareCut.evenTotal (LimeProfile.fixed p i v) x
    obtain ⟨q,w⟩ := counts3 i a v x
    unfold bit;omega
  have g (v w) := Nat.mul_le_mul (t v) (t w)
  have := g 0 1;have := g 0 2;have := g 1 2
  rw [cross i x a]
  have u : bit A (KiteFace.star i x) = 0 ∨ bit A (KiteFace.star i x) = 1 := by
    unfold bit;omega
  rcases u with u|u <;> simp only [u] at * <;> omega

def gap (i : Fin (d+1)) (b c : Box (d+1)) :=
  if axis b i = axis c i then 0 else jointSize (shrink b i) (shrink c i)

theorem free (p : ∀ t, tally A t % 2 = 0) (i : Fin (d+1))
    (a : ∀ b ∈ A, ∃ v, axis b i=.omitOne v) :
    3*census 1 1 (fun x => bit A (KiteFace.star i x)) ≤ duos A (gap i) := by
  have z := census_mono 1 1 (charge p i a)
  have e (b c : Box (d+1)) : census 1 1 (fun x => lights i x b c) = gap i b c := by
    by_cases m : axis b i = axis c i
    · simp [lights,gap,m,census_const]
    simp [lights,gap,m,jointSize]
  rw [census_mul,KiteFace.commute A (lights i)] at z
  simp only [e] at z
  exact z

end Ternary.NovaPoint
