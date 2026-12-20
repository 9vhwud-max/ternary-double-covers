import Ternary.CrossDividend

/-! The axis set can be taken from a single island, not the entire SCC.
A direction can be deleted even if the other SCCs are arbitrarily large. -/
namespace Ternary.Active.Refine.Cascade.Crossing
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i j k : Fin d}
  {K : Window d → Nat} {a x : Window d}

def Used (L : List (Box d)) (K : Window d → Nat) (i : Fin d) :=
  ∃ x, K x ≠ 0 ∧ serves L i x

noncomputable def width (L : List (Box d)) (K : Window d → Nat) :=
  sumI (fun j => if Used L K j then 1 else 0)

def omitOne (L : List (Box d)) (K : Window d → Nat) (j k : Fin d) :=
  Used L K k ∧ k ≠ j

theorem same_rank (s : Island L K a i) (u : Used L K j) : rank L j = rank L i := by
  obtain ⟨x,m,p⟩ := u
  exact (fixed_outside s.direction (s.connected _ m)).2 _ p

theorem width_bound (s : Island L K a i) : width L K ≤ sumI (component L i) := by
  apply sumI_mono
  intro j
  by_cases u : Used L K j
  · simp [u,component,same_component (same_rank s u).symm]
  simp [u]

private theorem convert_live (s : Island L K a i) (m : K x ≠ 0)
    (u : Used L K k) (o : field L k x % 2 = 1)
    (z : ∃ v, count L (put x k v) = 0) : serves L k x := by
  have e : ∃ l, serves L l x := by
    cases s.connected x m with
    | here => exact ⟨i,s.direction⟩
    | step _ t v => exact ⟨_,keep t v⟩
  obtain ⟨l,p⟩ := e
  have r := same_rank s (j:=l) ⟨x,m,p⟩
  exact ⟨⟨o,fun t f => by rw [same_rank s u,←r]; exact p.1.2 t f⟩,z⟩

private theorem stable (s : Island L K a i) (sub : ∀ k, A k → Used L K k) :
    Stable L A K := by
  have fix {x k} (p : Live L A k x) (m : K x ≠ 0) : ∀ v, K (put x k v) = K x :=
    s.closed _ k (convert_live s m (sub k p.1.1) p.1.2.1 p.2)
  intro k x p v
  by_cases m : K x = 0
  · by_cases n : K (put x k v) = 0
    · exact n.trans m.symm
    have g := fix (moved p v) n (axis x k)
    rw [put_twice,put_back] at g
    exact g.symm
  exact fix p m v

private theorem fresh (m : K x ≠ 0) (p : serves L k x)
    (all : ∀ l, Used L K l → l ≠ j → A l) (ne : k ≠ j) : Live L A k x :=
  ⟨⟨all k ⟨x,m,p⟩ ne,p.1.1,fun t _ => p.1.2 t⟩,p.2⟩

private theorem thin (w : width L K ≤ 5) (u : Used L K j) :
    Narrow L (omitOne L K j) := by
  intro k _
  have row (l) : band L (omitOne L K j) k l + (if l=j then 1 else 0) ≤
      if Used L K l then 1 else 0 := by
    by_cases e : l=j
    · subst l; simp [band,omitOne,u]
    by_cases v : Used L K l
    · simp [band,omitOne,v,e,component]; split <;> omega
    simp [band,omitOne,v,e]
  have h := sumI_mono row
  rw [sumI_add,sumI_delta] at h
  unfold width at w
  omega

theorem at_least_five (cov : Double L) (s : Island L K a i)
    (loss : subtotal K (count L) < census 1 1 K) : 5 ≤ width L K := by
  apply Nat.le_of_not_lt; intro low
  have n : Narrow L (Used L K) := by
    intro k _
    apply Nat.le_trans _ (show width L K ≤ 4 by omega)
    apply sumI_mono; intro l
    by_cases u : Used L K l
    · simp [band,u,component]; split <;> omega
    simp [band,u]
  have e (x) : K x * bare L (Used L K) x = 0 := by
    by_cases m : K x = 0
    · simp [m]
    by_cases z : count L x = 0
    · obtain ⟨k,p⟩ := live_at cov z
      have q : Live L (Used L K) k x := ⟨⟨⟨x,m,p⟩,p.1.1,fun t _ => p.1.2 t⟩,p.2⟩
      have h := (bounds q).1
      simp [bare,show degree L (Used L K) x ≠ 0 by omega]
    simp [bare,emptyAt,z]
  have t := balance cov n (stable s (fun _ v => v))
  have b : subtotal K (bare L (Used L K)) = 0 := by
    unfold subtotal; rw [funext e,census_const,Nat.zero_mul]
  omega

theorem lone_serves (s : Island L K a i) (u : Used L K j) (m : K x ≠ 0)
    (l : Lone L i j x) : serves L j x ∧ crowd L x = 1 := by
  have p := convert_live s m u l.2.1 ⟨axis x j,by rw [put_back,l.1]⟩
  have e (k) : vote L x k = if k=j then 1 else 0 := by
    by_cases a : serves L k x
    · have r := same_rank s (j:=k) ⟨x,m,a⟩
      simp [vote,l.2.2 k r a.1.1,p]
    have ne : k ≠ j := fun eq => a (eq.symm ▸ p)
    simp [vote,a,ne]
  exact ⟨p,by rw [crowd,funext e,sumI_delta]⟩

theorem degree_drop (s : Island L K a i) (m : K x ≠ 0) (p : serves L j x) :
    degree L (omitOne L K j) x + 1 = crowd L x := by
  have row (k) : bit L (omitOne L K j) x k + (if k=j then 1 else 0) = vote L x k := by
    by_cases e : k=j
    · subst k
      have b : ¬ Live L (omitOne L K j) j x := fun q => q.1.1.2 rfl
      simp [vote,p,bit,b]
    have iff : Live L (omitOne L K j) k x ↔ serves L k x :=
      ⟨fun q => convert_live s m q.1.1.1 q.1.2.1 q.2,
       fun q => fresh m q (fun _ a b => ⟨a,b⟩) e⟩
    simp [vote,bit,iff,e]
  have h := congrArg sumI (funext row)
  rw [sumI_add,sumI_delta] at h
  exact h

theorem island_account (cov : Double L) (s : Island L K a i) (w : width L K ≤ 5)
    (u : Used L K j) :
    108 * census 1 1 K + subtotal K (price L (omitOne L K j)) =
      108 * subtotal K (count L) + 108 * subtotal K (loneAt L i j) := by
  let B := omitOne L K j
  have eq (x) : K x * bare L B x = K x * loneAt L i j x := by
    by_cases m : K x = 0
    · simp [m]
    by_cases z : count L x = 0
    · by_cases l : Lone L i j x
      · obtain ⟨p,h⟩ := lone_serves s u m l
        have t := degree_drop s m p
        have g : degree L B x = 0 := by unfold B; omega
        simp [bare,emptyAt,z,g,loneAt,l]
      have nz : degree L B x ≠ 0 := by
        intro zero
        have only (k) (p : serves L k x) : k = j := by
          apply Classical.byContradiction; intro ne
          have v : Live L B k x := fresh m p (fun _ a b => ⟨a,b⟩) ne
          have := (bounds v).1; omega
        obtain ⟨k,p⟩ := live_at cov z
        have r := same_rank s (j:=k) ⟨x,m,p⟩
        apply l
        refine ⟨z,(only k p) ▸ p.1.1,fun t e o => only t ?_⟩
        exact ⟨⟨o,fun b f => by rw [e,←r]; exact p.1.2 b f⟩,axis x t,by rw [put_back,z]⟩
      simp [bare,nz,loneAt,l]
    simp [bare,emptyAt,z,loneAt,Lone]
  have t := balance cov (thin w u) (stable s (fun _ v => v.1))
  unfold subtotal at t ⊢
  rw [←funext eq]
  exact t

end Ternary.Active.Refine.Cascade.Crossing
