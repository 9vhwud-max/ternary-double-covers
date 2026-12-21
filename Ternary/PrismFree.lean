import Ternary.PrismCliques
import Ternary.PrismLocal

namespace Ternary.Prism
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay
open scoped Classical
set_option maxHeartbeats 4000000

variable {L : List (Box 6)}
open VaultEx

private theorem cover (v : Visible L) (b : Clan) (m : ∀ i, b i ∈ VaultEx.raw) :
    ∃ c : Fin 5 → Fin 3, ∀ i, (show Box 6 from (.one (c i),b i)) ∈ L := by
  have one (i) : ∃ u, (show Box 6 from (.one u,b i)) ∈ L := by
    have a : b i ∈ oddSlice L 0 none := v.mem_iff.mpr (m i)
    obtain ⟨z,mz,e⟩ := List.mem_map.mp a
    have p := List.mem_filter.mp mz
    have t : overlap none z.1 = 1 := of_decide_eq_true p.2
    have eq : z.2 = b i := e
    have r : ∃ u, z.1 = .one u := by
      cases d : z.1 with
      | one u => exact ⟨u,rfl⟩
      | omitOne u =>
        rw [d] at t
        have := (by decide +kernel : ∀ k, overlap none (.omitOne k) ≠ 1) u
        exact False.elim (this t)
    obtain ⟨u,s⟩ := r
    refine ⟨u,?_⟩
    have a : z = (show Box 6 from (.one u,b i)) := Prod.ext s eq
    rw [←a];exact p.1
  exact ⟨fun i => Classical.choose (one i),fun i => Classical.choose_spec (one i)⟩

private noncomputable def receipts (L : List (Box 6)) (w : Window 5) :=
  sum3 fun t => dark L (some t,w)

private theorem chordPay (v : Visible L) (h : Double L) (b : Clan) (c : Fin 5 → Fin 3)
    (m : ∀ i, (show Box 6 from (.one (c i),b i)) ∈ L) (e : Chord)
    (k : valid b e = true) : shade c e ≤ receipts L e.2.2 := by
  obtain ⟨ne,p,q,n,r⟩ := validTrue k
  unfold shade
  split
  · rename_i same
    have s := m e.2.1
    rw [←same] at s
    have u := Vault.same_echo h e.2.2 (c e.1) ((v.marks _).trans n)
      ((v.flip h _).mpr r) ne (m e.1) s p q
    have a : dark L (some (c e.1),e.2.2) = 1 := ite_eq_left u
    simp only [receipts,sum3]
    rcases (by omega : c e.1=0 ∨ c e.1=1 ∨ c e.1=2) with o|o|o <;> rw [o] at a <;> omega
  exact Nat.zero_le _

private theorem payList (v : Visible L) (h : Double L) (b : Clan) (m : ∀ i, b i ∈ VaultEx.raw)
    (t : List Chord) (k : t.all (valid b) = true) (r : Nat)
    (cost : ∀ c, r ≤ total t (shade c)) :
    r ≤ total t (fun e => receipts L e.2.2) := by
  obtain ⟨c,q⟩ := cover v b m
  exact Nat.le_trans (cost c) (total_le _ _ _ fun e a => chordPay v h b c q e
    (List.all_eq_true.mp k e a))

private theorem sumNodes (t : List Chord) (n : (t.map fun e => e.2.2).Nodup)
    (f : Window 5 → Nat) : total t (fun e => f e.2.2) ≤ census 1 1 f := by
  induction t generalizing f with
  | nil => exact Nat.zero_le _
  | cons e t ih =>
    rw [List.map_cons,List.nodup_cons] at n
    let g := fun w => if w=e.2.2 then 0 else f w
    let u := fun w => if w=e.2.2 then 1 else 0
    have p : (fun w => f e.2.2 * u w + g w) = f := by
      funext w;by_cases a : w=e.2.2 <;> simp [a,u,g]
    have r : total t (fun b => f b.2.2) ≤ total t (fun b => g b.2.2) := by
      apply total_le;intro i a
      have y : i.2.2 ≠ e.2.2 := fun z => n.1 (List.mem_map.mpr ⟨i,a,z⟩)
      simp [g,y]
    have a := congrArg (census 1 1) p
    rw [census_add,census_mul] at a
    have b : 1 ≤ census 1 1 u := Purse.delta _
    have s := Nat.mul_le_mul_left (f e.2.2) b
    have := ih n.2 g
    rw [total_cons];omega

/-- No SCC hypothesis or prescribed prefix colours. -/
theorem fiveEchoes (v : Visible L) (h : Double L) :
    5 ≤ fund (fun y => ¬VaultEx.slice y) (dark L) := by
  obtain ⟨ma,mb,va,vb,nd⟩ := cert
  have a := payList v h clanA ma tableA va 3 (fun c => (palette c).1)
  have b := payList v h clanB mb tableB vb 2 (fun c => (palette c).2)
  have t := sumNodes (tableA ++ tableB) nd (receipts L)
  have k : 5 ≤ census 1 1 (receipts L) := by
    simp only [total,List.map_append,List.sum_append] at t a b
    omega
  unfold VaultEx.slice;rw [fund_eq,census]
  change 5 ≤ census 1 1 (fun a : Window 5 => 1*0+1*(dark L (some 0,a) +
    dark L (some 1,a) + dark L (some 2,a)))
  simp only [Nat.one_mul,Nat.zero_add]
  exact k

end Ternary.Prism
