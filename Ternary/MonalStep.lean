import Ternary.MonalParity

/-! The full induction step from any closed block with the uniform local price property. -/
namespace Ternary.Monal
open Lower Chart
set_option maxHeartbeats 3020000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Parrotbill
/-- A pivot may depend on the mask list. -/
def Pivot (L : List (Box (d+1))) :=
  ∀ U, CheckAt L U 1 → ∃ i, Solo L i ∧
    2^d≤(singles L i).length+(singles U i).length+1

theorem firm_missing (s : Weka.Below L) (p : FlareCut.Balanced L)
    (h : CheckAt L U 1) (r : Treecreeper.Vein L V) {i : Fin (d+1)}
    (q : Solo L i) (t : ¬Tri L i) : 2^(d+1)+1≤L.length+U.length := by
  apply combine s h r i (k:=0) (by decide) (by simp)
  have y := (Weka.star s i).plain _ 0 (by decide) (fresh p (each h i) t)
  obtain ⟨a,m,_,e⟩ := q
  have := List.length_pos_of_mem (free_mem m e)
  unfold Enough live at y;split at y <;> omega

theorem missing (s : Weka.Below L) (p : FlareCut.Balanced L)
    {i : Fin (d+1)} (q : Solo L i) (t : ¬Tri L i) : Weka.Result L :=
  ⟨fun _ _ w h => plain_missing s p w h t,
    fun _ _ h r => firm_missing s p h r q t⟩

theorem finish (s : Weka.Below L) (p : FlareCut.Balanced L) (y : Pivot L) :
    Weka.Result L := by
  constructor
  · intro U e w h
    obtain ⟨i,q,b⟩ := y U (nonpoint h)
    by_cases t : Tri L i
    · exact plain_active s w h q t b
    exact plain_missing s p w h t
  intro U V h r
  obtain ⟨i,q,b⟩ := y U h
  by_cases t : Tri L i
  · exact combine s h r i (k:=1) (by decide) (fun _ => t) (by omega)
  exact firm_missing s p h r q t

theorem paid_block {n : Nat} {f : Fin n → Fin d}
    (s : Weka.Below A) (p : FlareCut.Balanced A)
    (b : Block A f) (m : ∀ i, Solo A (f i)) (w : Crane.Standard n) : Weka.Result A := by
  cases d with
  | zero => exact Fin.elim0 (f ⟨0,b.pos⟩)
  | succ d =>
    apply finish s p
    intro U h
    obtain ⟨i,e⟩ := exit_price (g:=f) (L:=A) (U:=U) ⟨b,p,s,h⟩ w
    exact ⟨f i,m i,e⟩

end Ternary.Monal
