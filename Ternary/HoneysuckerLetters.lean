import Ternary.HoneysuckerRoot

/-! All nonempty paths made of letters retain the full or nonpoint induction budget. -/
namespace Ternary.Honeysucker
open Lower Chart
set_option maxHeartbeats 3120000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
open Broadbill Fernbird Songlark
open Parrotbill
variable {g : Fin n → Fin (d+1)}
variable {e : Nat}

theorem no_star {I J : Type} {Z : Path I} (f : I → J) :
    ¬Trogon.Starred (relabel f Z) ↔ ¬Trogon.Starred Z := by
  constructor
  · rintro h ⟨i,m⟩
    exact h ⟨f i,relabel_mem.mpr ⟨(i,none),m,rfl⟩⟩
  rintro h ⟨j,m⟩
  obtain ⟨⟨i,v⟩,a,t⟩ := relabel_mem.mp m
  simp at t
  exact h ⟨i,t.2 ▸ a⟩

theorem letters {Z : Path (Fin d)} (s : Valid Z) (w : ¬Trogon.Starred Z)
    (r : Weka.Below A) (start : Z=[] → Weka.Result A)
    (l : e≤1) (t : CheckAt A M e) :
    2^(d-Z.length)+unit (0<mass id A Z)≤mass id A Z+mass id M Z+e := by
  induction d with
  | zero =>
    have z : Z=[] := by
      cases Z with
      | nil => rfl
      | cons a _ => exact Fin.elim0 a.1
    subst Z
    rw [mass_empty,mass_empty,List.length_nil,Nat.sub_zero]
    have h := (start rfl).plain M e l t
    unfold Enough live at h
    unfold unit
    split at h <;> split <;> omega
  | succ d ih =>
    cases Z with
    | nil =>
      rw [mass_empty,mass_empty,List.length_nil,Nat.sub_zero]
      have h := (start rfl).plain M e l t
      unfold Enough live at h
      unfold unit
      split at h <;> split <;> omega
    | cons a Z =>
      obtain ⟨i,v⟩ := a
      cases v with
      | none => exact (w ⟨i,List.mem_cons_self⟩).elim
      | some v =>
        obtain ⟨m,b⟩ := List.nodup_cons.mp s
        obtain ⟨Y,rfl⟩ := shrink_path i m
        have h : ¬Trogon.Starred Y := by
          apply (no_star (old i)).mp
          rintro ⟨j,y⟩
          exact w ⟨j,List.mem_cons_of_mem _ y⟩
        obtain ⟨a,g⟩ := Weka.tree_iff.mp (Weka.child r i (some v))
        rw [mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
        exact ih (original (old_inj i) b) h g (fun _ => a) (fixed_check t i v)

theorem plain (q : Region f A M) (s : Valid X) (b : X≠[])
    (w : ¬Trogon.Starred X) (l : e≤1) (t : CheckAt A M e) :
    2^(n-X.length)+unit (0<mass id A (relabel f X))≤Songlark.toll f A M X+e := by
  have z : relabel f X=[] → Weka.Result A := by
    intro h;exact (b (by simpa [relabel] using h)).elim
  have y := letters (valid_relabel q.block.inj s) ((no_star f).mpr w) q.below z l t
  rw [relabel_len] at y
  have := shift q s
  omega

end Ternary.Honeysucker
