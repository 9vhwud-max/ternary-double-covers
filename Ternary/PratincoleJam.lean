import Ternary.PratincoleCrowd

/-! A single original coordinate is common to the two expensive groups. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


noncomputable def rate : {d : Nat} → List (Box d) → Fin d → Nat
  | 0, _, i => Fin.elim0 i
  | _+1, B, i => Fin.cases (bill (Triple B))
      (fun k => rate (B.map (fun b => b.2)) k) i

theorem rate_zero (B : List (Box (j+1))) : rate B 0 = bill (Triple B) := by
  rw [rate];rfl

theorem rate_succ (B : List (Box (j+1))) (i : Fin j) :
    rate B i.succ = rate (B.map (fun b => b.2)) i := by
  rw [rate,Fin.cases_succ]

def Jam (A : List (List (Box j))) (i : Fin j) :=
  (∃ C∈A, 3≤rate C i) ∨
  ∃ C∈A, ∃ D∈A, C≠D ∧ 2≤rate C i ∧ 2≤rate D i

theorem project_jam {i : Fin j} (h : Jam (strip V) i) : Jam V i.succ := by
  rcases h with ⟨C,hc,ht⟩|⟨C,hc,D,hd,hne,ht,hg⟩
  · obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hc
    exact .inl ⟨B,hb,by rwa [rate_succ]⟩
  obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hc
  obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hd
  exact .inr ⟨B,hb,P,hp,by rintro rfl;exact hne rfl,
    by rwa [rate_succ],by rwa [rate_succ]⟩

theorem allocate (h : ∀ i, ¬Jam A i) : Share A := by
  induction j with
  | zero => trivial
  | succ d ih =>
    refine ⟨without_crowd ?_,ih (fun i hj => h i.succ (project_jam hj))⟩
    simpa only [Jam,Crowd,rate_zero] using h 0

theorem obstruction (h : DawnMix.Mixed A.flatten M) (he : Solid A)
    (ha : A.flatten.length+M.length<2^j+groups A) : ∃ i, Jam A i := by
  apply Classical.byContradiction
  intro hn
  exact Nat.not_le.mpr ha (broadcast h he (allocate (fun i hi => hn ⟨i,hi⟩)))

end Ternary.Pratincole
