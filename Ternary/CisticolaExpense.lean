import Ternary.CisticolaProjection

/-! Every deficit testing all mixed positions needs common three-colour support. -/
namespace Ternary.Cisticola
open Lower Chart
set_option maxHeartbeats 2790000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {I J : Type} {X Y : Path I} {i : I} {u : Cut} {f : I → Fin d}
/-- All mixed positions must be among the tested ones.
Tricolour and arrow assumptions are unnecessary. -/
theorem all_mixed (p : FlareCut.Balanced A) (h : Fills A M)
    (a : ∀ i j, f i=f j → i=j) (r : Valid X)
    (t : ∀ k, Solo A k → ∃ i∈X.map Prod.fst, f i=k) :
    Ends (d-X.length) (mass f A X) (mass f M X) (¬Spark (family f A) X) := by
  have w : Frame A M (relabel f X) (¬Spark (family f A) X) := by
    refine ⟨p,?_,fun x _ _ => h x,fun z m => z (spark_relabel a m)⟩
    intro k y s
    obtain ⟨i,v,e⟩ := t _ s
    apply y
    rw [relabel_axes]
    exact List.mem_map.mpr ⟨i,v,e⟩
  have z := terminal (valid_relabel a r) w
  rw [relabel_len,mass_relabel,mass_relabel] at z
  exact z

theorem full_price (p : FlareCut.Balanced A) (h : Fills A M)
    (a : ∀ i j, f i=f j → i=j) (r : Valid X)
    (t : ∀ k, Solo A k → ∃ i∈X.map Prod.fst, f i=k)
    (g : Live (At (family f A) X)) :
    2^(d-X.length)+1≤mass f A X+mass f M X := by
  have z := (all_mixed p h a r t).1
  rw [yes (visible g)] at z
  omega

theorem expense (p : FlareCut.Balanced A) (h : Fills A M)
    (a : ∀ i j, f i=f j → i=j) (r : Valid X)
    (t : ∀ k, Solo A k → ∃ i∈X.map Prod.fst, f i=k)
    (g : mass f A X + mass f M X < 2^(d-X.length)) :
    Spark (family f A) X ∧ mass f A X=0 ∧ 2^(d-X.length)=mass f M X+1 := by
  have z := all_mixed p h a r t
  have v := z.1
  have e : mass f A X=0 := by
    by_cases y : 0<mass f A X
    · rw [yes y] at v;omega
    omega
  refine ⟨?_,e,by omega⟩
  apply Classical.byContradiction;intro c
  have := z.2 c
  omega

end Ternary.Cisticola
