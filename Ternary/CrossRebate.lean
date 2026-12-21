import Ternary.OrbitLine

namespace Ternary.Active.Refine.Foot.Offset.Free.Cross
open Lower Chart SupportCode Carrier Dual
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
  {p : Pair d} {C : List (Pair d)}

theorem move (m : b ∈ atPoint L x) (i : Fin d) :
    b ∈ atPoint L (flip b x i) := by
  obtain ⟨a,e⟩ := Carrier.marked.mp m
  exact Carrier.marked.mpr ⟨a,by simpa only [oddHit,vol_flip] using e⟩

theorem stable (m : b ∈ atPoint L x) (i : Fin d) :
    bit L (flip b x i) i = bit L x i := by
  have nz {y} (q : b ∈ atPoint L y) : count L y ≠ 0 := by
    rw [←point_size]; intro g; rw [List.length_eq_zero_iff.mp g] at q; contradiction
  have h := nz (move m i)
  unfold Chart.flip at h
  unfold bit
  simp only [nz m,h,ne_eq,not_false_eq_true,and_true,Chart.flip,field_self,put_twice]

private theorem trace (m : b ∈ atPoint L x) (i : Fin d) :
    edge (axis b i) (axis x i) = 1 := by
  obtain ⟨a,e⟩ := Carrier.marked.mp m
  have q := carried (i:=i) (x:=x) (u:=axis x i) a (by rw [put_back,e])
  have w := in_line (List.mem_filter.mp q).2 (axis x i)
  rw [put_back,e] at w
  exact w.symm

private theorem swap_set :
    ∀ s t : Side, ∀ u : Cut, isPair s = 1 → isPair t = 1 → s ≠ t →
      edge s u = 1 → edge t u = 1 →
      ∀ f : Cut → Nat, f u + f (switch s u) + f (switch t u) = sum3 (fun a => f (some a)) := by
  intro s t u h g ne a b f
  obtain _|r := s
  · contradiction
  obtain _|w := t
  · contradiction
  obtain _|v := u
  · have z : ∀ r : Fin 3, edge (.omitOne r) none = 0 := by decide
    rw [z] at a; contradiction
  have choice (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases choice r with rfl|rfl|rfl <;> rcases choice w with rfl|rfl|rfl <;>
    rcases choice v with rfl|rfl|rfl <;> try contradiction
  all_goals simp [edge,overlap,Side.hit,switch,sum3] at a b ⊢ <;> omega

private theorem complete_side :
    ∀ s t : Side, ∀ u : Cut, isPair s = 1 → isPair t = 1 →
      edge s u = 1 → edge t u = 0 → edge t (switch s u) = 1 := by
  intro s t u; cases s <;> cases t <;> cases u
  all_goals first | (rename_i r w v; revert r w v; decide) | (rename_i r w; revert r w; decide)

private theorem coords_aux {y : Window d} {z : Box d}
    (f : ∀ j, edge (axis z j) (axis y j) = 1) : oddHit y z = 1 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have a : overlap y.1 z.1 % 2 = 1 := f 0
    have g : vol y.2 z.2 % 2 = 1 := ih (fun j => f j.succ)
    change overlap y.1 z.1 * vol y.2 z.2 % 2 = 1
    rw [Nat.mul_mod,a,g]

theorem common_third (cov : Double L) (a : b ∈ atPoint L x) (g : c ∈ atPoint L x)
    (h : bit L x i ≠ 0) :
    ∃ e, e ≠ b ∧ e ≠ c ∧ e ∈ atPoint L (flip b x i) ∧ e ∈ atPoint L (flip c x i) := by
  obtain ⟨m,n,e,k,u,v,w⟩ := Free.complete cov h a g
  have r {z} (t : z ∈ atPoint L x) (p : isPair (axis z i) = 1) :
      e ≠ z ∧ e ∈ atPoint L (flip z x i) := by
    have o := trace t i
    constructor
    · intro q; subst z; omega
    apply Carrier.marked.mpr; refine ⟨k,?_⟩
    unfold Chart.flip
    apply coords_aux
    intro j
    by_cases l : i = j
    · subst j; rw [axis_put_self]; exact complete_side _ _ _ p u o v
    rw [axis_put_other _ i j _ l]; exact w j l
  exact ⟨e,(r a m).1,(r g n).1,(r a m).2,(r g n).2⟩

theorem three_slots (cov : Double L) (q : atPoint L x = [b,c]) (h : bit L x i ≠ 0) :
    deg L x + deg L (flip b x i) + deg L (flip c x i) ≤ pairs b + pairs c + 1 := by
  have a : b ∈ atPoint L x := by simp [q]
  have g : c ∈ atPoint L x := by simp [q]
  obtain ⟨m,n,_⟩ := Free.complete cov h a g
  obtain ⟨r,z,_⟩ := Orbit.cert h
  have ne := Stream.separated cov (show Stream.Uses L (rank L i) i x from ⟨rfl,r,none,z⟩) q
  have le {u : Box d} {y : Window d} (w : u ∈ atPoint L y) (j : Fin d) :
      bit L y j ≤ isPair (axis u j) := by
    by_cases k : bit L y j = 0
    · omega
    rw [(Free.complete cov k w w).1]; unfold bit; split <;> omega
  have side (j : Fin d) : bit L x j + bit L (flip b x i) j + bit L (flip c x i) j ≤
      isPair (axis b j) + isPair (axis c j) + (if j=i then 1 else 0) := by
    have hb := le (move a i) j
    have hc := le (move g i) j
    by_cases u : bit L x j = 0
    · omega
    have k := Free.complete cov u a g
    have s := Orbit.across cov z j
    have p := swap_set _ _ _ m n ne (trace a i) (trace g i) (fun v => bit L (put x i v) j)
    rw [put_back] at p
    simp only [allAt,sum4] at s
    unfold Chart.flip
    rw [k.1,k.2.1]; omega
  have t := sumI_mono side
  simp only [sumI_add,sumI_delta,sumI_pairs] at t
  exact t

theorem crossed (cov : Double L) (q : atPoint L x = [b,c]) (h : bit L x i ≠ 0)
    {e : Box d} (u : e ∈ atPoint L (flip b x i)) (v : e ∈ atPoint L (flip c x i)) :
    deg L x + deg L (flip b x i) + deg L (flip c x i) ≤ pairs b + pairs e + 1 ∧
    deg L x + deg L (flip b x i) + deg L (flip c x i) ≤ pairs c + pairs e + 1 := by
  have a : b ∈ atPoint L x := by simp [q]
  have g : c ∈ atPoint L x := by simp [q]
  obtain ⟨m,n,_⟩ := Free.complete cov h a g
  obtain ⟨r,z,_⟩ := Orbit.cert h
  have ne := Stream.separated cov (show Stream.Uses L (rank L i) i x from ⟨rfl,r,none,z⟩) q
  have le {u : Box d} {y : Window d} (w : u ∈ atPoint L y) (j : Fin d) :
      bit L y j ≤ isPair (axis u j) := by
    by_cases k : bit L y j = 0
    · omega
    rw [(Free.complete cov k w w).1]; unfold bit; split <;> omega
  have cross (o : Box d) (mo : o ∈ atPoint L x)
      (ho : ∀ j, bit L (flip b x i) j ≤ isPair (axis o j) ∨
        bit L (flip c x i) j ≤ isPair (axis o j)) :
      deg L x + deg L (flip b x i) + deg L (flip c x i) ≤ pairs o + pairs e + 1 := by
    have side (j : Fin d) : bit L x j + bit L (flip b x i) j + bit L (flip c x i) j ≤
        isPair (axis o j) + isPair (axis e j) + (if j=i then 1 else 0) := by
      have hb := le u j
      have hc := le v j
      have hx := le mo j
      have hh := ho j
      have s := Orbit.across cov z j
      have p := swap_set _ _ _ m n ne (trace a i) (trace g i) (fun t => bit L (put x i t) j)
      rw [put_back] at p
      simp only [allAt,sum4] at s
      have small : bit L x j + bit L (flip b x i) j + bit L (flip c x i) j ≤
          2 + (if j=i then 1 else 0) := by unfold Chart.flip; omega
      omega
    have t := sumI_mono side
    simp only [sumI_add,sumI_delta,sumI_pairs] at t
    exact t
  exact ⟨cross b a (fun j => Or.inl (le (move a i) j)),
    cross c g (fun j => Or.inr (le (move g i) j))⟩

end Ternary.Active.Refine.Foot.Offset.Free.Cross
