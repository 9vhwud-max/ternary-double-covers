import Ternary.RiflebirdImpossible

/-! Renaming a list of actual cuts preserves support and multiplicity. -/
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
def relabel (g : I → J) (X : Path I) : Path J :=
  X.map (fun e => (g e.1,e.2))

def read (f : I → Fin d) (b : Box d) : I → Side := fun i => axis b (f i)

def family (f : I → Fin d) (A : List (Box d)) : Pool I :=
  fun x => ∃ b∈A, x=read f b

noncomputable def mass (f : I → Fin d) (A : List (Box d)) (X : Path I) :=
  total A (fun b => unit (Rosella.Test X (read f b)))

theorem relabel_mem {g : I → J} {e : J × Cut} :
    e∈relabel g X ↔ ∃ z∈X, (g z.1,z.2)=e := List.mem_map

theorem relabel_axes (g : I → J) (X : Path I) :
    (relabel g X).map Prod.fst=(X.map Prod.fst).map g := by
  simp [relabel,List.map_map,Function.comp_def]

theorem relabel_len (g : I → J) (X : Path I) : (relabel g X).length=X.length := by
  simp [relabel]

theorem injective_map (g : I → J) (a : ∀ i j, g i=g j → i=j) (x : List I) :
    (x.map g).Nodup ↔ x.Nodup := by
  induction x with
  | nil => simp
  | cons i x ih =>
    have h : g i∈x.map g ↔ i∈x := by
      constructor
      · intro y
        obtain ⟨j,hj,e⟩ := List.mem_map.mp y
        exact a j i e ▸ hj
      exact fun t => List.mem_map_of_mem t
    simp only [List.map_cons,List.nodup_cons,h,ih]

theorem valid_relabel {g : I → J} (a : ∀ i j, g i=g j → i=j) (r : Valid X) :
    Valid (relabel g X) := by
  unfold Valid;rw [relabel_axes]
  exact (injective_map g a _).mpr r

theorem original {g : I → J} (a : ∀ i j, g i=g j → i=j) (r : Valid (relabel g X)) : Valid X := by
  unfold Valid at *
  rw [relabel_axes] at r
  exact (injective_map g a _).mp r

theorem shrink_path (i : Fin (d+1)) {X : Path (Fin (d+1))} (h : Free X i) :
    ∃ Y, relabel (old i) Y=X := by
  induction X with
  | nil => exact ⟨[],rfl⟩
  | cons e X ih =>
    obtain ⟨j,v⟩ := e
    simp [Free] at h
    obtain ⟨k,hk⟩ := old_onto i j (Ne.symm h.1)
    obtain ⟨Y,t⟩ := ih (by simpa [Free] using h.2)
    refine ⟨(k,v)::Y,?_⟩
    change (old i k,v)::relabel (old i) Y=_
    rw [hk,t]

theorem reindex (g : I → J) (x : J → Side) :
    Rosella.Test (relabel g X) x ↔ Rosella.Test X (x ∘ g) := by
  constructor
  · exact fun y e h => y (g e.1,e.2) (relabel_mem.mpr ⟨e,h,rfl⟩)
  intro y e h
  obtain ⟨x,hx,rfl⟩ := relabel_mem.mp h
  exact y x hx

theorem mass_relabel (f : I → Fin d) (A : List (Box d)) (X : Path I) :
    mass id A (relabel f X)=mass f A X := by
  unfold mass
  simp only [reindex]
  rfl

theorem spark_relabel (a : ∀ i j, f i=f j → i=j)
    (h : Spark (family id A) (relabel f X)) : Spark (family f A) X := by
  obtain ⟨j,m,g⟩ := h
  obtain ⟨⟨i,u⟩,mi,r⟩ := relabel_mem.mp m
  simp at r
  obtain ⟨rfl,rfl⟩ := r
  refine ⟨i,mi,?_⟩
  intro v
  obtain ⟨x,⟨b,hb,rfl⟩,e,t⟩ := g v
  refine ⟨read f b,⟨b,hb,rfl⟩,e,?_⟩
  intro z hz n
  exact t (f z.1,z.2) (relabel_mem.mpr ⟨z,hz,rfl⟩) (fun y => n (a _ _ y))

end Ternary.Cisticola
