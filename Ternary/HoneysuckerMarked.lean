import Ternary.HoneysuckerLetters

/-! Every nonempty prefix of an odd witness has a full extra unit of price. -/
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
variable {B : List (Box d)}

def Marked (f : Fin n → Fin d) (B : List (Box d)) (X : Crane.Cuts n) :=
  ∃ x, Along (relabel f X) x ∧ Active.count B x%2=1

theorem start (f : Fin n → Fin d) (r : Treecreeper.Vein A B) : Marked f B [] := by
  obtain ⟨w,s⟩ := r.used
  exact ⟨w,by simp [Along,relabel],s⟩

theorem marked_guard (q : Region f A M) (b : X≠[]) (w : ¬Trogon.Starred X) :
    Weka.Guard A (relabel f X) := by
  refine ⟨q.even,q.below,fun e => (b (by simpa [relabel] using e)).elim,?_⟩
  intro i y
  exact ((no_star f).mpr w ⟨i,y⟩).elim

theorem high (q : Region f A M) (s : Valid X) (b : X≠[])
    (r : Treecreeper.Vein A B) (m : Marked f B X) :
    2^(n-X.length)+1≤Songlark.toll f A M X := by
  have w : ¬Trogon.Starred X := by
    rintro ⟨i,h⟩
    obtain ⟨x,y,t⟩ := m
    have u : HasStar x := ⟨f i,y _ (relabel_mem.mpr ⟨(i,none),h,rfl⟩)⟩
    have := r.clear x u;omega
  have t : Thread A B (relabel f X) := by
    refine ⟨?_,fun x _ e => r.enters x e,m⟩
    rintro x _ ⟨j,_,v⟩
    exact r.clear x ⟨j,v⟩
  have a := (Weka.price (valid_relabel q.block.inj s)
    (marked_guard q b w) (Parrotbill.external q)).2 ⟨B,t⟩
  rw [relabel_len] at a
  have := shift q s
  omega

theorem two {h : Fin 3 → Nat} (s : sum3 h=2) (w : ∀ v, h v≤1) :
    ∃ u v, u≠v ∧ h u=1 ∧ h v=1 := by
  have := w 0;have := w 1;have := w 2
  unfold sum3 at s
  by_cases a : h 0=1
  · by_cases b : h 1=1
    · exact ⟨0,1,by decide,a,b⟩
    exact ⟨0,2,by decide,a,by omega⟩
  exact ⟨1,2,by decide,by omega,by omega⟩

end Ternary.Honeysucker
