import Ternary.IcterineChange

/-! Among four entries a tricoloured column admits just one collision. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem in_four {α : Type} {T : List α} {b c r t : α}
    (h : T.length≤4) (hb : b∈T) (hc : c∈T) (hr : r∈T) (ht : t∈T)
    (p : [b,c,r,t].Nodup) {x : α} (hx : x∈T) : x=b ∨ x=c ∨ x=r ∨ x=t := by
  by_cases e : x∈[b,c,r,t]
  · simpa using e
  have h₁ := List.nodup_cons.mpr ⟨e,p⟩
  have h₂ : [x,b,c,r,t] ⊆ T := by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl <;> assumption
  have h₃ := h₁.length_le_of_subset h₂
  change 5≤_ at h₃
  omega

theorem collision {b c : Box d} (s : A.length≤4) (m : Tri A k)
    (hb : b∈A) (hc : c∈A) (ne : b≠c) (e : axis b k=axis c k)
    (q : axis b j=axis c j) :
    ∀ x∈A, ∀ y∈A, axis x k=axis y k → axis x j=axis y j := by
  obtain ⟨u,v,n,hu,hv⟩ := other_sides (axis b k)
  obtain ⟨r,hr,er⟩ := m u
  obtain ⟨t,ht,et⟩ := m v
  have p : [b,c,r,t].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.nodup_nil,
      List.not_mem_nil,not_false_eq_true,and_true,not_or]
    grind
  intro x hx y hy a
  have g := in_four s hb hc hr ht p hx
  have f := in_four s hb hc hr ht p hy
  grind

theorem no_three {l : Fin d} (p : FlareCut.Balanced A) (s : A.length≤4)
    (u : Tri A j) (v : Tri A k) (w : Tri A l)
    (jk : j≠k) (jl : j≠l) (kl : k≠l) : False := by
  obtain ⟨b,hb,c,hc,ne,eq⟩ := change_of_tri p s u
  obtain ⟨x,hx,y,hy,n,f⟩ := change_of_tri p s v
  have a : b≠c := fun e => ne (by rw [e])
  exact n (collision s w hb hc a (eq l jl.symm) (eq k jk.symm) x hx y hy (f l kl.symm))

end Ternary.Icterine
