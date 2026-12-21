import Ternary.HubTightPriceSum
namespace Ternary.Active.Refine.Foot.Offset.HubTight
open Chart Lower Corner Cascade Toll Toll.Contact RG Front
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}


private theorem conflict (h : Double L) (w : Five L) (s : Island L K a i)
    (t : Exception L K x j)
    (ss : subtotal K (single L) = 1) (star : axis x j = none)
    (ch : ∀ v : Fin 3, crowd L (put x j (some v)) = 1 ∨ crowd L (put x j (some v)) = 4) :
    False := by
  have nx (v : Fin 3) : K (put x j (some v)) ≠ 0 := by rw [s.closed _ _ t.dir]; exact t.has
  have z (v : Fin 3) : 0 < count L (put x j (some v)) := by
    have p := odd_unique h j x t.dir.1.1
    rw [allAt,sum4,sum3,←star,put_back,show emptyAt L x = 1 by simp [emptyAt,t.hole]] at p
    unfold emptyAt at p
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> (repeat' split at p) <;> omega
  have sep (v u : Fin 3) (e : v ≠ u) :
      crowd L (put x j (some v)) = 4 ∨ crowd L (put x j (some u)) = 4 := by
    have ne : put x j (some v) ≠ put x j (some u) := fun q => e (Option.some.inj (by
      simpa only [axis_put_self] using congrArg (fun y => axis y j) q))
    have p := pair s (nx _) (nx _) ne (single L)
    simp [single,z,ss] at p; have := ch v; have := ch u; (repeat' split at p) <;> omega
  have p := Refine.pressure x t.dir t.hole
  have := competitors x t.dir
  have := w j
  have u : allAt j (crowd L) x=10 := by
    have := sep 0 1 (by decide); have := sep 1 2 (by decide); have := sep 0 2 (by decide)
    have := ch 0; have := ch 1; have := ch 2
    rw [allAt,sum4,sum3,←star,put_back,t.solo] at p ⊢
    have := t.solo; omega
  obtain ⟨v,v4⟩ : ∃ v : Fin 3, crowd L (put x j (some v)) = 4 :=
    (sep 0 1 (by decide)).elim (fun q => ⟨_,q⟩) (fun q => ⟨_,q⟩)
  let y := put x j (some v)
  obtain ⟨k,ne,g⟩ : ∃ k, j ≠ k ∧ serves L k y := by
    apply Classical.byContradiction; intro no
    have f (k) : vote L y k ≤ if k=j then 1 else 0 := by
      by_cases kj : k=j
      · rw [ite_eq_left kj]; unfold vote; split <;> decide
      simp [vote,kj,show ¬serves L k y from fun p => no ⟨k,Ne.symm kj,p⟩]
    have q := sumI_mono f
    rw [sumI_delta] at q
    change crowd L y ≤ 1 at q; unfold y at q; omega
  obtain ⟨b,r⟩ := g.2
  have e : put y k b ≠ x := by
    intro f; have v := congrArg (fun a => axis a j) f
    simp [y,axis_put_other _ _ _ _ (Ne.symm ne),axis_put_self,star] at v
  have n : K (put y k b) ≠ 0 := by rw [s.closed _ _ g]; exact nx _
  have py := (t.other _ _ n r (keep g b) e).1
  have rk := (fixed_outside s.direction (s.connected _ n)).2 k (keep g b)
  have large : 5 ≤ sumI (component L i) := by
    have := competitors _ py.1.1
    rw [py.1.2.2.2.1] at this
    have q (l) : component L k l ≤ component L i l := by
      by_cases ck : component L k l=0
      · omega
      rw [show component L i l = 1 from ite_eq_left (same_component (rk.symm.trans (rank_eq ck)))]
      unfold component; split <;> decide
    have := sumI_mono q; omega
  have := (Contact.spread h w s t (by omega) large).1; omega

/-- The putative low-cost single would give the exceptional line degrees
(1,4,4), contradicting the equal contact counts against its four rivals. -/
theorem gap (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (b : subtotal K (lateHole L) = 0)
    (sm : subtotal K (spare L) < 20) (ss : subtotal K (single L) = 1) :
    50*subtotal K (emptyAt L) + 40 < 60*subtotal K (occupied L) := by
  obtain ⟨x,n,z,r⟩ : ∃ x, K x ≠ 0 ∧ count L x=0 ∧ 10 ≤ spare L x := by
    apply Classical.byContradiction; intro no
    have c : Clean L K := fun y k g => Nat.lt_of_not_ge (fun p => no ⟨_,k,g,p⟩)
    have := clean_twenty h w s c; omega
  obtain ⟨j,g⟩ := live_at h z
  have one : crowd L x=1 := by
    have f := point_lower (fun t => K t * multiple L t) x
    change _ ≤ subtotal K (multiple L) at f
    have := (crowd_size w g).1
    rw [m,show K x = 1 by have := s.binary x; omega,Nat.one_mul] at f
    simp [multiple,z] at f; omega
  have star := High.star h s m b n z g
  have price := estimate h w s m sm n r g
  have := local_min h w s
  apply Nat.lt_of_not_ge; intro bad
  have small : subtotal K (spare L) = 10 ∧ subtotal K (lost L j) = 0 := by omega
  have exc : Exception L K x j := by
    refine ⟨n,z,g,one,?_⟩
    intro y l k q h1 ne
    have := pair s k n ne (spare L)
    obtain ⟨py,lo⟩ := pure_of_small q h1 (by omega)
    exact ⟨py,by omega⟩
  apply conflict h w s exc ss star
  intro v
  have f := point_lower (fun y => K y * lost L j y) (put x j (some v))
  change _ ≤ subtotal K (lost L j) at f
  rw [small.2,s.closed _ _ g,show K x = 1 by have := s.binary x;omega,Nat.one_mul] at f
  have t := odd_unique h j x g.1.1
  rw [allAt,sum4,sum3,←star,put_back,show emptyAt L x = 1 by simp [emptyAt,z]] at t
  have pv : count L (put x j (some v)) ≠ 0 := by
    intro o; have e : emptyAt L (put x j (some v)) = 1 := ite_eq_left o
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
  simp [lost,pv,keep g,put_twice,←star,put_back,r] at f
  omega

end Ternary.Active.Refine.Foot.Offset.HubTight
