import Ternary.MyrtleSource

/-! The point, one-axis and two-axis columns of the very same cut. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

def tip (L : List (Box d)) (i j k : Fin d) (v : Z) :=
  freqAt L (cube i j k) i v

theorem tip_rev (L : List (Box d)) (i j k : Fin d) (v : Z) :
    tip L i j k v = tip L i k j v := by
  unfold tip; rw [cube23]

theorem tip_sum (L : List (Box d)) (i j k : Fin d) :
    sum3 (tip L i j k) = 2*Sora.count L i j k :=
  mass_at L _ i 1 (fun _ hb => cube_first hb)

theorem tip_cap (L : List (Box d)) (i j k : Fin d) (v : Z) :
    tip L i j k v ≤ Sora.count L i j k :=
  Nat.le.intro (split_total L _ i v)

theorem transverse (b : Box d) (i : Fin d) :
    touch b i 0 + touch b i 1 + touch b i 2 = 1 + wide b i :=
  side_mass (axis b i)

theorem points_sum (L : List (Box d)) (ij : i ≠ j) (v : Z) :
    sum3 (points L i j v) = sources L i v + 2*Y L i j v := by
  unfold points sources Y
  rw [sum3tot,← total_scale,← total_plus]
  apply same; intro b _
  have r := wide2 b ij
  have t := transverse b j
  have p := hit_bit b i v
  have h := wide_bit b j
  simp only [ij,ite_false,sum3]
  unfold wide touch at *
  rcases h with e|e <;> rcases p with f|f <;> simp [e,f] at t ⊢ <;> (repeat' split) <;> omega

theorem dots_sum (L : List (Box d)) (s : Distinct i j k) (v w : Z) :
    sum3 (dots L i j k v w) = points L i j v w + 2*row L i j k v w := by
  unfold dots points row
  rw [sum3tot,← total_scale,← total_plus]
  apply same; intro b _
  have r := wide3 b s.1 s.2.1 s.2.2
  have t := transverse b k
  have p := hit_bit b i v
  have q := hit_bit b j w
  have h := wide_bit b k
  have a := s.2.1.symm
  have c := s.2.2.symm
  simp only [a,c,or_self,ite_false,sum3]
  rcases h with e|e <;> rcases p with f|f <;> rcases q with g|g <;> simp [e,f,g] at t ⊢ <;> (repeat' split) <;> omega

theorem dots_cap (L : List (Box d)) (s : Distinct i j k) (v w u : Z) :
    dots L i j k v w u ≤ points L i j v w + row L i j k v w := by
  unfold dots points row
  rw [← total_plus]
  apply total_le; intro b _
  have p := hit_bit b i v
  have q := hit_bit b j w
  have r := hit_bit b k u
  have h := wide_bit b k
  have a := s.2.1.symm
  have c := s.2.2.symm
  grind

theorem no_unit (H : Double L) (s : Distinct i j k) (e : points L i j v w = 0) :
    row L i j k v w ≠ 1 := by
  intro a
  have h (u : Z) : dots L i j k v w u = 0 := by
    have := dots_cap L s v w u
    have := dots_even H s.1 s.2.1 s.2.2 v w u
    omega
  have := dots_sum L s v w
  simp [sum3,e,a,h] at this

theorem Base.row_sum (H : Base L) (s : Distinct i j k) (v : Z) :
    sum3 (row L i j k v) = Y L i k v + 2*tip L i j k v := by
  unfold row Y tip freqAt
  rw [sum3tot,← total_scale,← total_plus]
  apply same; intro b hb
  have t := transverse b j
  have p := hit_bit b i v
  have a := s.2.1
  have c := s.2.2.symm
  have q := wide3 b s.1 s.2.1 s.2.2
  have e := H.no_pair hb
  have := wide_bit b k
  have := wide_bit b j
  have := wide_bit b i
  simp only [a,Ne.symm a,c,or_self,ite_false,sum3,cube]
  unfold wide touch at *
  grind

theorem Base.row_parts (H : Base L) (s : Distinct i j k) (v w : Z) :
    face L (cube i j k) i j v w ≤ row L i j k v w ∧
    row L i j k v w ≤ face L (cube i j k) i j v w + Y L i k v := by
  unfold face row Y
  rw [← total_plus]
  have a := s.2.1
  have c := s.2.2.symm
  constructor <;> apply total_le <;> intro b hb
  all_goals
    have p := hit_bit b i v
    have r := hit_bit b j w
    have q := wide3 b s.1 s.2.1 s.2.2
    have e := H.no_pair hb
    have := wide_bit b k
    have := wide_bit b j
    have := wide_bit b i
    simp only [a,Ne.symm a,c,or_self,ite_false,cube]
    unfold wide touch at *
    grind

theorem row_part_cap (L : List (Box d)) (i j k : Fin d) (v w : Z) :
    face L (cube i j k) i j v w ≤ tip L i j k v := by
  apply total_le; intro b _
  rcases hit_bit b j w with e|e <;> simp [e]

end Ternary.Myrtle
