import Ternary.JackdawSelect

/-! A single occurrence certifies variation on each of its letters. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

def Same (A : List (Box d)) (k : Fin d) :=
  ∀ b∈A, ∀ c∈A, axis b k=axis c k

theorem many {i : Fin (d+1)} (h : ¬Same L i) : 3 ≤ reach L i := by
  apply Classical.byContradiction;intro r
  apply h
  intro b hb c hc
  apply Classical.byContradiction
  intro e
  let f : Cut → Nat
    | some v => live (restrictList L i v)
    | none => live (singles L i)
  have m := four_mono (f:=fun t => max (shows t (axis b i)) (shows t (axis c i)))
    (g:=f) (fun t => Nat.max_le.mpr ⟨reach_one hb i t,reach_one hc i t⟩)
  have := Nat.le_trans (spread _ _ e) m
  simp only [reach,Greylag.four,sum3,f] at *
  omega

theorem tri_varies {k : Fin d} (h : Tri A k) : ¬Same A k := by
  intro e
  obtain ⟨b,hb,u⟩ := h 0
  obtain ⟨c,hc,v⟩ := h 1
  have := e b hb c hc
  rw [u,v] at this
  contradiction

theorem cover_two (v w : Fin 3) :
    ∃ t, (Side.omitOne t).hit v=1 ∧ (Side.omitOne t).hit w=1 := by
  revert v w;decide

/-- A tricoloured first axis connects any two letters. If the
second axis varies, one occurrence sees only varying fixed children. -/
theorem special {i : Fin (d+1)} {k : Fin d}
    (hi : Tri L i) (hk : ¬Same L (old i k)) :
    ∃ b∈L, ∀ v, (axis b i).hit v=1 → ¬Same (restrictList L i v) k := by
  apply Classical.byContradiction
  intro no
  have g (b) (m : b∈L) : ∃ v, (axis b i).hit v=1 ∧ Same (restrictList L i v) k := by
    apply Classical.byContradiction;intro r
    exact no ⟨b,m,fun v t h => r ⟨v,t,h⟩⟩
  apply hk
  intro b hb c hc
  obtain ⟨v,hv,sv⟩ := g b hb
  obtain ⟨w,hw,sw⟩ := g c hc
  obtain ⟨t,p,q⟩ := cover_two v w
  obtain ⟨a,ha,r⟩ := hi t
  rw [←r] at p q
  have y := sv _ (letter_mem hb hv) _ (letter_mem ha p)
  have z := sw _ (letter_mem ha q) _ (letter_mem hc hw)
  rw [←old_box,←old_box]
  exact y.trans z

end Ternary.Jackdaw
