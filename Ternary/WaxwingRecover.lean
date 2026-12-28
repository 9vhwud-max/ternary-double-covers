import Ternary.WaxwingCharge

/-! One panel letter child recovers part of another hue's charge. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}

open DawnMix HaloAxis HaloLiftAxis KiteCore SupportCode
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
variable {L : List (Box (d+1))}

theorem bucket_rest (L : List (Box (d+1))) (i : Fin (d+1)) {v u : Fin 3} (z : v≠u) :
    ∃ R, (restrictList L i u).Perm (bucket L i (.omitOne v)++R) := by
  let f := fun x : Box (d+1) => decide ((axis x i).hit u=1)
  let g := fun x : Box (d+1) => decide (axis x i=.omitOne v)
  have e : (L.filter f).filter g=L.filter g := by
    rw [List.filter_filter]
    apply congrArg (fun h => L.filter h)
    funext b
    by_cases t : axis b i=.omitOne v
    · simp [g,f,t,Side.hit,Ne.symm z]
    simp [g,t]
  have q := (List.filter_append_perm g (L.filter f)).symm.map (fun x => shrink x i)
  rw [List.map_append,e] at q
  exact ⟨_,q⟩

theorem subpanel (h : Panel A) (p : Twice A) (q : A.Perm (P++B)) :
    Panel (P++B) ∧ Twice (P++B) := by
  constructor
  · intro i
    rcases h i with t|⟨v,t⟩
    · exact .inl (fun b m => t b (q.mem_iff.mpr m))
    exact .inr ⟨v,fun b m => t b (q.mem_iff.mpr m)⟩
  intro y;rw [←perm_hit q];exact p y

/-- Scaled by the size of the rest of the child. -/
def gift (m k : Nat) := if k=3 ∧ 6≤m then 5 else k

theorem recover (p : Twice L) (i : Fin (d+1)) {v u : Fin 3} (z : v≠u)
    (h : Panel (restrictList L i u)) (t : 2≤(KiteFace.hue L i v).length) :
    gift (restrictList L i u).length (KiteFace.hue L i v).length*2^d≤
      2^((restrictList L i u).length-(KiteFace.hue L i v).length)*
        rebate (bucket L i (.omitOne v)) := by
  obtain ⟨R,e⟩ := bucket_rest L i z
  obtain ⟨a,b⟩ := subpanel h (Shearwater.fixed_twice p i u) e
  have y := e.length_eq
  rw [List.length_append] at y
  rw [←LimeFree.hueSize] at t ⊢
  rw [y,Nat.add_sub_cancel_left]
  unfold gift
  split
  · next w => exact three a b w.1 (by omega)
  rw [Nat.mul_comm]
  exact compression a b t

end Ternary.Waxwing
