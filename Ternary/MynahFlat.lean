import Ternary.MynahUnique

/-! A nonconstant pair column on four distinct even entries is tricoloured. -/
namespace Ternary.Mynah
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem pop_sum (A : List (Box d)) (j : Fin d) {u v : Fin 3} (e : u≠v) :
    pop A j u+pop A j v≤A.length := by
  rw [pop,pop,←total_plus]
  have g : A.length=total A (fun _ => 1) := by simp [total_const]
  rw [g]
  apply total_le
  intro b _
  by_cases f : axis b j=.omitOne u
  · simp [f,e]
  rw [ite_eq_right f];split <;> decide

theorem four_flat (p : FlareCut.Balanced A) (s : A.length≤4)
    (n : A.Nodup) (a : Paired A j) (h : ¬Tri A j) : Flat A j := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    intro b hb c hc
    obtain ⟨u,g⟩ := a _ hb
    obtain ⟨v,f⟩ := a _ hc
    by_cases e : u=v
    · rw [g,f,e]
    have := missing_length p a n h ⟨b,hb,g⟩
    have := missing_length p a n h ⟨c,hc,f⟩
    have := pop_sum A j e
    omega

theorem common_member {B : List (Box d)} (p : FlareCut.Balanced (A++B))
    (a : A.length=2) (b : B.length=2) {x} (g : x∈A) (h : x∈B) : A⊆B := by
  obtain ⟨r,s,rfl⟩ := two_entries a
  obtain ⟨t,u,rfl⟩ := two_entries b
  have z (y) : (hit r y + (hit s y + (hit t y + (hit u y + 0))))%2=0 := by
    simpa only [tally,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil] using p y
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g h
  have k : (r=t ∧ s=u) ∨ (r=u ∧ s=t) := by
    rcases g with e|e <;> rcases h with m|m
    · left;refine ⟨e.symm.trans m,?_⟩;apply box_ext;intro y
      have k := z y;have := Goldcrest.hit01 s y;have := Goldcrest.hit01 u y
      rw [←m,←e] at k
      omega
    · right;refine ⟨e.symm.trans m,?_⟩;apply box_ext;intro y
      have k := z y;have := Goldcrest.hit01 s y;have := Goldcrest.hit01 t y
      rw [←m,←e] at k;omega
    · right;refine ⟨?_,e.symm.trans m⟩;apply box_ext;intro y
      have k := z y;have := Goldcrest.hit01 r y;have := Goldcrest.hit01 u y
      rw [←m,←e] at k;omega
    · left;refine ⟨?_,e.symm.trans m⟩;apply box_ext;intro y
      have k := z y;have := Goldcrest.hit01 r y;have := Goldcrest.hit01 t y
      rw [←m,←e] at k;omega
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢
  grind

end Ternary.Mynah
