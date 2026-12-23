import Ternary.BirchCentre

/-! Reindex the actual five-dimensional cover, not just its ten low entries. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

variable {d : Nat} {s i j k l : Fin 5} {L : List (Box 5)}

def word {α : Type} : {n : Nat} → (Fin n → α) → Word α n
  | 0, _ => ()
  | _+1, g => (g 0,word (fun i => g i.succ))

theorem get {α : Type} (g : Fin d → α) (i : Fin d) : axis (word g) i = g i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun i => g i.succ) i

def arrange (s i j k l : Fin 5) (b : Box 5) : Box 5 :=
  (axis b i,axis b j,axis b k,axis b l,axis b s,())

private theorem bit (b : Box d) (x : Point d) : hit b x = 0 ∨ hit b x = 1 := by
  induction d with
  | zero => exact .inr rfl
  | succ n ih =>
    have a := ih b.2 x.2
    rw [hit]
    cases b.1 <;> simp [Side.hit] <;> grind

private theorem mul_one_iff (a b : Nat) : a*b=1 ↔ a=1 ∧ b=1 := by
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      constructor
      · rw [Nat.succ_mul,Nat.mul_succ]; omega
      · rintro ⟨e,f⟩; rw [e,f]

private theorem all_axes (b : Box d) (x : Point d) :
    hit b x = 1 ↔ ∀ i, (axis b i).hit (axis x i) = 1 := by
  induction d with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩
  | succ n ih =>
    rw [hit,mul_one_iff,ih]
    exact ⟨fun ⟨a,c⟩ => Fin.cases a c,fun h => ⟨h 0,fun i => h i.succ⟩⟩

theorem permute (fr : Five s i j k l) (h : Double L) :
    Double (L.map (arrange s i j k l)) := by
  intro x
  let g (p) := if p=i then x.1 else if p=j then x.2.1 else if p=k then x.2.2.1
    else if p=l then x.2.2.2.1 else x.2.2.2.2.1
  have e (b : Box 5) : hit (arrange s i j k l b) x = hit b (word g) := by
    have a := bit (arrange s i j k l b) x
    have c := bit b (word g)
    suffices eq : hit (arrange s i j k l b) x = 1 ↔ hit b (word g) = 1 by omega
    rw [all_axes b]
    obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
    simp only [arrange,hit,mul_one_iff,get,and_true]
    have gi : g i = x.1 := by simp [g]
    have gj : g j = x.2.1 := by simp [g,ij.symm]
    have gk : g k = x.2.2.1 := by simp [g,ik.symm,jk.symm]
    have gl : g l = x.2.2.2.1 := by simp [g,il.symm,jl.symm,kl.symm]
    have gs : g s = x.2.2.2.2.1 := by simp [g,si,sj,sk,sl]
    constructor
    · rintro ⟨a,b,c,d,e⟩ p
      rcases all p with rfl|rfl|rfl|rfl|rfl <;>
        simp only [gi,gj,gk,gl,gs] <;> assumption
    · intro y
      exact ⟨by rw [← gi]; exact y i,by rw [← gj]; exact y j,
        by rw [← gk]; exact y k,by rw [← gl]; exact y l,by rw [← gs]; exact y s⟩
  simpa only [tally,List.map_map,Function.comp_def,e] using (show tally L (word g)=2 from h _)

theorem ordered_pairs (fr : Five s i j k l) (b : Box 5) :
    pairs (arrange s i j k l b) = pairs b := by
  rw [← sumI_pairs b,five_sum fr,← sumI_pairs]
  change isPair (axis b i) + (isPair (axis b j) + (isPair (axis b k) +
    (isPair (axis b l) + (isPair (axis b s) + 0)))) = _
  omega

private theorem reindex (f : Box 5 → Box 5) (A : List (Box 5)) (w : Box 5 → Nat) :
    total (A.map f) w = total A (fun b => w (f b)) := by
  induction A with
  | nil => rfl
  | cons b A ih => simp only [List.map_cons,total_cons,ih]

theorem ordered_ranks (fr : Five s i j k l) (A : List (Box 5)) (n) :
    C (A.map (arrange s i j k l)) n = C A n := by
  simp only [C,reindex,ordered_pairs fr]

def low (L : List (Box 5)) : Edges := edge L 4 0 1 2 3

theorem ordered_low (fr : Five s i j k l) (A : List (Box 5)) :
    low (A.map (arrange s i j k l)) = edge A s i j k l := by
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  have f := five_intro si sj sk sl ij ik il jk jl kl
  simp only [low,edge,Xij,ij,ik,il,jk,jl,kl,si.symm,sj.symm,sk.symm,sl.symm,
    show (0 : Fin 5)≠1 by decide,show (0 : Fin 5)≠2 by decide,show (0 : Fin 5)≠3 by decide,
    show (0 : Fin 5)≠4 by decide,show (1 : Fin 5)≠2 by decide,show (1 : Fin 5)≠3 by decide,
    show (1 : Fin 5)≠4 by decide,show (2 : Fin 5)≠3 by decide,show (2 : Fin 5)≠4 by decide,
    show (3 : Fin 5)≠4 by decide,ite_false,reindex,ordered_pairs f]
  rfl

theorem labelled (h : Double L) (x : Exceptional L) :
    ∃ A : List (Box 5), Double A ∧ Exceptional A ∧ Xi A 4 = 3 ∧
      low A ∈ templates ∧ ∀ k, C A k = C L k := by
  have b := x.2.2.1
  obtain ⟨s,i,j,k,l,fr,hs,_,e⟩ := graph h x.2.1 b (by have := x.2.2.2; omega)
  refine ⟨_,permute fr h,?_,?_,?_,ordered_ranks fr L⟩
  · simpa only [Exceptional,List.length_map,ordered_ranks fr] using x
  · simp only [Xi,reindex,ordered_pairs fr]
    exact hs
  · rwa [ordered_low fr]

end Ternary.Cedar
