import Ternary.WagtailIncidence

/-! Each ordinary column on a solitary positive support sees precisely the same packet from both ends. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

structure Strip (L : List (Box d)) (i j k : Fin d) : Prop where
  dist : Distinct i j k
  left : Xij L i k = 0
  right : Xij L j k = 0

theorem Strip.rev (P : Strip L i j k) : Strip L j i k :=
  ⟨⟨P.dist.1.symm,P.dist.2.2,P.dist.2.1⟩,P.right,P.left⟩

def loadAt (L : List (Box d)) (i j k : Fin d) := freqAt L (packet i j k) k

theorem load_rev (L : List (Box d)) (i j k : Fin d) :
    loadAt L i j k = loadAt L j i k := by unfold loadAt; rw [packet_swap i j]

theorem load_sum (L : List (Box d)) (D : Distinct i j k) :
    sum3 (loadAt L i j k) = Xij L i j + 2*count L i j k := by
  have p : loadAt L i j k = fun w =>
      freqAt L (pair i j) k w + freqAt L (cube i j k) k w := by
    funext w; simp only [loadAt,freqAt,packet,Nat.add_mul,total_plus]
  rw [p,sum3_add,mass_at L (pair i j) k 0 (fun _ => pair_out D.2.1 D.2.2 D.1),
    mass_at L (cube i j k) k 1 (fun _ => cube_third),Sora.pair_total L D.1,Nat.one_mul]
  rfl

theorem Strip.no_pair (P : Strip L i j k) (v w : Z) :
    face L (pair j k) i k v w = 0 := by
  apply vanish; intro b hb
  have r : pair j k b = 0 := by
    have t := term hb (pair j k)
    rw [Sora.pair_total L P.dist.2.2,P.right] at t
    omega
  rw [r,Nat.zero_mul,Nat.zero_mul]

theorem Strip.only (P : Strip L i j k) (H : Hub L s o) (v w : Z)
    (h : j=s → w ≠ o k) : row L i k j v w = face L (packet i j k) i k v w := by
  rw [incidence L P.dist,P.no_pair]
  have f : face L (line j) i k v w = 0 := by
    apply vanish; intro b hb
    unfold line
    split
    · next e =>
      by_cases c : j=s
      · subst j
        rw [H.fixed hb e P.dist.2.2.symm ((Xij_symm L _ _).trans P.right),
          ite_eq_right (h rfl),Nat.mul_zero]
      · rw [H.thin hb e c,Nat.zero_mul,Nat.zero_mul]
    · simp
  rw [f,Nat.zero_add]

theorem packet_mass (L : List (Box d)) (i j k : Fin d) (w : Z) :
    sum3 (fun v => face L (packet i j k) i k v w) = 2*loadAt L i j k w := by
  simp only [face_flip (i:=i) (k:=k)]
  exact face_sum L _ k i w 1 (fun _ => packet_i)

theorem Strip.col_sum (P : Strip L i j k) (H : Hub L s o) (w : Z)
    (h : j=s → w ≠ o k) :
    sum3 (fun v => row L i k j v w) = 2*loadAt L i j k w := by
  simp only [fun v => P.only H v w h, packet_mass]

theorem Strip.col_limit (P : Strip L i j k) (H : Hub L s o) (w : Z) :
    3*col L s o i j k w ≤ 3+2*loadAt L i j k w := by
  have g (v : Z) : row L i k j v w = face L (line j) i k v w +
      face L (packet i j k) i k v w := by rw [incidence L P.dist,P.no_pair,Nat.add_zero]
  have f : sum3 (fun v => face L (line j) i k v w) ≤ 3 := by
    simp only [face_flip (i:=i) (k:=k)]
    have x (b : Box d) (q : line j b ≠ 0) : wide b i = 0 := by
      have := wide2 b P.dist.1
      unfold line at q; split at q <;> omega
    rw [face_sum L (line j) k i w 0 x,Nat.one_mul,← H.lines]
    apply total_le; intro b _
    unfold line; have := wide_bit b j; have := hit_bit b k w
    split <;> grind
  have t := col_cost H P.dist P.left w
  simp only [g,sum3_add,packet_mass] at t
  omega

end Ternary.Wagtail
