import Ternary.LettersInvert

/-! Recover the six independent colours after placing the common pair
axis first. All lists refer to occurrences, including in the conclusion. -/
namespace Ternary.Label
namespace Recovery
open scoped Classical

variable {f g : F → F} {U V W : List R}

private theorem unique_word (hf : ∀ i j, f i=f j → i=j)
    (hg : ∀ i j, g i=g j → i=j) (q : P) :
    n perms (fun s => permuted f g s=q) ≤ 1 := by
  by_cases h : 0 < n perms (fun s => permuted f g s=q)
  · obtain ⟨s,_,rfl⟩ := npos.mp h
    have eq : n perms (fun t => permuted f g t=permuted f g s) =
        n perms (fun t => t=s) := by
      apply ncongr
      intro t _
      refine ⟨fun he => ?_, fun he => by rw [he]⟩
      have h₀ : act t 0 = act s 0 := congrArg (fun p : P => p.1) he
      have h₁ : act t 1 = act s 1 := hf _ _ (congrArg (fun p : P => p.2.1) he)
      have h₂ : act t 2 = act s 2 := hg _ _ (congrArg (fun p : P => p.2.2.1) he)
      have aux (a b : S3) :
          act a 0 = act b 0 → act a 1 = act b 1 → act a 2 = act b 2 → a=b := by
        cases a <;> cases b <;> decide
      exact aux _ _ h₀ h₁ h₂
    rw [eq]
    cases s <;> simp [perms]
  · omega

private theorem project_all (hf : ∀ i j, f i=f j → i=j)
    (hg : ∀ i j, g i=g j → i=j) (hw : W.length=6)
    (ha : ∀ a q, n V (fun u => u.2=q ∧ u.1=a) + n W (fun u => u.2=q ∧ u.1≠a) =
      n perms (fun s => permuted f g s = q)) :
    (W.map Prod.snd).Perm (perms.map (permuted f g)) := by
  apply perm_of_nle (by simp [hw,perms])
  intro q
  rw [nmap,nmap]
  have h₀ := ha 0 q
  have h₁ := ha 1 q
  have h₂ := ha 2 q
  have ht := ntri W (fun u => u.2=q) Prod.fst
  have hu := unique_word hf hg q
  have e : n W (fun u => u.2=q) ≤ n perms (fun s => permuted f g s = q) := by omega
  exact e

private theorem match_colours (hv : V.length=6) (hw : W.length=6)
    (ha : ∀ a q, n V (fun u => u.2=q ∧ u.1=a) + n W (fun u => u.2=q ∧ u.1≠a) =
      n perms (fun s => permuted f g s = q))
    (hp : (W.map Prod.snd).Perm (perms.map (permuted f g))) : V.Perm W := by
  apply perm_of_nle (hv.trans hw.symm)
  rintro ⟨a,q⟩
  have eq (L : List R) :
      n L (fun u => u=(a,q)) = n L (fun u => u.2=q ∧ u.1=a) := by
    apply ncongr
    rintro ⟨b,p⟩ _
    simp [and_comm]
  have hm := nperm hp (fun p => p=q)
  rw [nmap, nmap] at hm
  have e : n W (fun u => u.2=q) = n perms (fun s => permuted f g s=q) := hm
  have hl : n W (fun u => u.2=q ∧ u.1=a) + n W (fun u => u.2=q ∧ u.1≠a) =
      n W (fun u => u.2=q) := nsplit W (fun u => u.2=q) (fun u => u.1=a)
  have hn := ha a q
  rw [eq,eq]
  rw [e] at hl
  exact Nat.le_of_eq (Nat.add_right_cancel (hn.trans hl.symm))

private theorem choose_colours (hf : ∀ i j, f i=f j → i=j)
    (hg : ∀ i j, g i=g j → i=j) (hw : W.length=6)
    (hp : (W.map Prod.snd).Perm (perms.map (permuted f g))) :
    ∃ c : Colour, W.Perm (labels f g c) := by
  have exist (s : S3) : ∃ a : F, (a,permuted f g s) ∈ W := by
    have hm : permuted f g s ∈ W.map Prod.snd :=
      hp.mem_iff.mpr (List.mem_map.mpr ⟨s,mem_perms s,rfl⟩)
    obtain ⟨⟨a,q⟩,ha,hq⟩ := List.mem_map.mp hm
    change q = _ at hq
    subst q
    exact ⟨a,ha⟩
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice exist
  refine ⟨c,List.Perm.symm ?_⟩
  apply perm_of_nle (by simp [labels,hw,perms])
  intro r
  rw [labels,nmap]
  let p (s : S3) := (c s,permuted f g s) = r
  by_cases h : 0 < n perms p
  · obtain ⟨s,_,he⟩ := npos.mp h
    have lo : 0 < n W (fun u => u=r) :=
      npos.mpr ⟨(c s,permuted f g s),hc s,he⟩
    have hi := unique_word hf hg r.2
    have hl := nboth (L := perms) (p := p) (q := fun _ => False)
      (t := fun t => permuted f g t = r.2)
      (fun _ _ hh => hh) (fun _ hh => congrArg Prod.snd hh) (fun _ hh => False.elim hh)
    change n perms p ≤ n W (fun u => u=r)
    omega
  · exact Nat.le_trans (Nat.le_of_not_gt h) (Nat.zero_le _)

end Recovery

open Recovery in
theorem recover (U V W : List (Fin 3 × Point 3))
    (hu : U.length = 9) (hv : V.length = 6) (hw : W.length = 6)
    (h : Double (U.map thin ++ (V.map thick ++ W.map full))) :
    ∃ f g : Fin 3 → Fin 3, (∀ i j, f i = f j → i = j) ∧
      (∀ i j, g i = g j → i = j) ∧ ∃ c : Colour,
      (U.map thin ++ (V.map thick ++ W.map full)).Perm (family f g c) := by
  obtain ⟨f,g,hf,hg,hd⟩ := get_thin (U:=U) (V:=V) (W:=W) hu h
  have ha := active_counts (U:=U) (V:=V) (W:=W) h hf hg hd
  have hp := project_all hf hg hw ha
  have hm := match_colours hv hw ha hp
  obtain ⟨c,hc⟩ := choose_colours hf hg hw hp
  exact ⟨f,g,hf,hg,c,(hd.map thin).append (((hm.trans hc).map thick).append (hc.map full))⟩

end Ternary.Label
