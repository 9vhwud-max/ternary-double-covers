import Ternary.KiteFarBase

/-! Disjointness of canonical masks and of the doubled aligned list. -/
namespace Ternary.KiteFar
open Lower Chart DawnMix SupportCode Beacon IrisDist JadeDist
set_option maxHeartbeats 2600000
variable {d : Nat} {b c a : Box d} {L M A : List (Box d)}

structure Safe (L : List (Box d)) : Prop where
  nodup : L.Nodup
  contact : ∀ a ∈ L, ∀ c ∈ L, Touch a c → a = c
  distant : ∀ a ∈ L, ∀ c ∈ L, ¬Edge a c

theorem safe (h : Tight A M) (n : L.Nodup) (s : ∀ c ∈ L, c ∈ M) : Safe L := by
  refine ⟨n,?_,?_⟩
  · intro a u c v t
    by_cases e : a = c
    · exact e
    obtain ⟨x,i,j⟩ := t
    have f (R : List (Box d)) : a ∈ R → c ∈ R → 2 ≤ tally R x := by
      induction R with
      | nil => simp
      | cons b R ih =>
        have w (k : Box d) (p : k ∈ R) : hit k x ≤ tally R x := by
          obtain ⟨S,W,rfl⟩ := List.mem_iff_append.mp p
          simp [tally];omega
        simp only [List.mem_cons]
        change _ → _ → 2 ≤ hit b x + tally R x
        rintro (rfl|q) (rfl|r)
        · contradiction
        · have := w _ r;omega
        · have := w _ q;omega
        · have := ih q r;omega
    have := f M (s _ u) (s _ v)
    have := h.1.1 x;omega
  intro a u c v e
  have p := (ordinary h (List.mem_append.mpr (Or.inr (s _ u)))
    (List.mem_append.mpr (Or.inr (s _ v))) e).1
  exact (List.nodup_append.mp (unique h.1)).2.2 a p a (s _ u) rfl

theorem mono (p : Safe M) (n : L.Nodup) (s : ∀ c ∈ L, c ∈ M) : Safe L :=
  ⟨n,fun _ u _ v => p.contact _ (s _ u) _ (s _ v),
    fun _ u _ v => p.distant _ (s _ u) _ (s _ v)⟩

theorem packed (n : L.Nodup) (p : ∀ a ∈ L, ∀ c ∈ L, Touch a c → a = c) : cap L 1 := by
  intro x
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    change hit a x + tally L x ≤ 1
    rcases CometCore.hitBit a x with h|h
    · rw [h,Nat.zero_add]
      exact ih (List.nodup_cons.mp n).2 (fun y i z j =>
        p _ (List.mem_cons_of_mem _ i) _ (List.mem_cons_of_mem _ j))
    have t := total_le L (fun c => hit c x) (fun _ => 0) (by
      intro c v
      rcases CometCore.hitBit c x with k|k
      · omega
      have q := p a List.mem_cons_self c (List.mem_cons_of_mem _ v) ⟨x,h,k⟩
      exact False.elim ((List.nodup_cons.mp n).1 (q.symm ▸ v)))
    rw [total_const,Nat.zero_mul] at t
    change tally L x ≤ 0 at t;omega

private theorem common (u : support b = support a) (v : support b = support c)
    (e : canon b a = canon b c) : Touch a c := by
  induction d with
  | zero => exact ⟨(),rfl,rfl⟩
  | succ d ih =>
    have k (r s t : Side) (p : pairBit r = pairBit s) (q : pairBit r = pairBit t)
        (x : (if pairBit r then r else s) = (if pairBit r then r else t)) :
        ∃ i, s.hit i=1 ∧ t.hit i=1 := by
      revert p q x
      cases r with
      | one i | omitOne i => cases s with
        | one j | omitOne j => cases t with
          | one h | omitOne h => revert i j h; decide +kernel
    obtain ⟨p,f⟩ := supp.mp u
    obtain ⟨q,g⟩ := supp.mp v
    obtain ⟨i,l,m⟩ := k _ _ _ p q (congrArg Prod.fst e)
    obtain ⟨x,r,s⟩ := ih f g (congrArg Prod.snd e)
    exact ⟨(i,x),by simp [hit,l,r],by simp [hit,m,s]⟩

private theorem equal (u : Aligned b a) (v : Aligned b c) (t : Touch a c) : a=c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨⟨p,f⟩,r⟩ := layers.mp u
    obtain ⟨⟨q,g⟩,s⟩ := layers.mp v
    obtain ⟨⟨i,x⟩,l,m⟩ := t
    have h (w : Box (d+1)) (y : hit w (i,x)=1) : w.1.hit i = 1 ∧ hit w.2 x = 1 := by
      simp only [hit] at y
      have := CometCore.hitBit w.2 x
      rcases this with a|a <;> simp [a] at y ⊢
      exact y
    have k (a c : Side) (_x : pairBit a=false) (_y : pairBit c=false)
        (l : a.hit i=1) (m : c.hit i=1) : a=c := by
      revert _x _y l m
      cases a with
      | one r | omitOne r =>
        cases c with
        | one t | omitOne t => clear h l m;revert r t i;decide
    refine Prod.ext ?_ (ih r s ⟨x,(h _ l).2,(h _ m).2⟩)
    by_cases w : pairBit b.1=true
    · exact (f w).symm.trans (g w)
    exact k _ _ (by simp [←p,w]) (by simp [←q,w]) (h _ l).1 (h _ m).1

theorem alignedCap (n : L.Nodup) (u : ∀ c ∈ L, Aligned b c) : cap L 1 :=
  packed n (fun _ i _ j => equal (u _ i) (u _ j))

theorem canonCap (p : Safe L) (u : ∀ c ∈ L, support b = support c) :
    cap (L.map (canon b)) 1 := by
  apply alignedCap (b:=b)
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun {a c} i j e x => e (p.contact a i c j (common (u _ i) (u _ j) x))) p.nodup
  intro y m
  obtain ⟨c,v,rfl⟩ := List.mem_map.mp m
  exact (normalize (u _ v)).1

theorem spinCap (p : Safe L) (u : ∀ c ∈ L, Aligned b c) (v : b ∉ L) :
    cap (L ++ L.map (spin b)) 1 := by
  have law (c) (i : c ∈ L) := flipEdge (u c i) (fun e => v (e.symm ▸ i))
  apply alignedCap (b:=b)
  · rw [List.nodup_append]
    refine ⟨p.nodup,List.pairwise_map.mpr ?_,?_⟩
    · apply List.Pairwise.imp _ p.nodup
      intro a c e k
      have := congrArg (spin b) k
      rw [(spinLaw b a).1,(spinLaw b c).1] at this
      exact e this
    intro a i c j e
    obtain ⟨y,t,rfl⟩ := List.mem_map.mp j
    subst a
    exact p.distant _ t _ i (law y t).2
  intro c i
  rcases List.mem_append.mp i with q|q
  · exact u _ q
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp q
  exact (law a m).1

end Ternary.KiteFar
