import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_121634.Core
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 512
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 8938538619 1000000000000000000) 961731399716016665) 1000000000000000000) 470564084986243880) 1000000000000000000) 394928918482374295) 1000000000000000000) 814509353382364651) 1000000000000000000) 201249532111268951) 1000000000000000000) 793354572124324033) 1000000000000000000) 902502588541297713) 1000000000000000000) 297622432670722730)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 10726246343 1000000000000000000) 954077679659219998) 1000000000000000000) 564676901983492656) 1000000000000000000) 473914702178849154) 1000000000000000000) 977411224058837581) 1000000000000000000) 441499438533522742) 1000000000000000000) 152025486549188840) 1000000000000000000) 683003106249557255) 1000000000000000000) 957146919204867276)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 12619113345 1000000000000000000) 828326681952023527) 1000000000000000000) 723149296451167831) 1000000000000000000) 145782002563351947) 1000000000000000000) 32248498892750095) 1000000000000000000) 813528751215909108) 1000000000000000000) 414147631234339812) 1000000000000000000) 568238948528890889) 1000000000000000000) 361349316711608560)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13355637471 1000000000000000000) 71225126423931515) 1000000000000000000) 722554897411352724) 1000000000000000000) 14212858744092333) 1000000000000000000) 45803858750303603) 1000000000000000000) 351283347590378511) 1000000000000000000) 628981150567083381) 1000000000000000000) 395178964979993470) 1000000000000000000) 452478654262869760)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407603346 1000000000000000000) 151304507647333602) 1000000000000000000) 124270744930157291) 1000000000000000000) 580986197148043437) 1000000000000000000) 687863763597662002) 1000000000000000000) 711256755796972443) 1000000000000000000) 613438635551055889) 1000000000000000000) 478487182262900810) 1000000000000000000) 351549134401372160)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407807926 1000000000000000000) 820848549984871490) 1000000000000000000) 950625460264621687) 1000000000000000000) 587329935306297008) 1000000000000000000) 442977448960781863) 1000000000000000000) 686381587396241115) 1000000000000000000) 434734742314166555) 1000000000000000000) 940848600484775015) 1000000000000000000) 44616064818216960)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407807929 1000000000000000000) 942597098847186273) 1000000000000000000) 910239236969444018) 1000000000000000000) 900783322580063136) 1000000000000000000) 98668673514857287) 1000000000000000000) 274768220802268387) 1000000000000000000) 129003177701362428) 1000000000000000000) 774192761570871467) 1000000000000000000) 260109520434626560)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407807929 1000000000000000000) 942597099574024998) 1000000000000000000) 205846127439963814) 1000000000000000000) 395998898511282403) 1000000000000000000) 621620416268583029) 1000000000000000000) 620646167694378705) 1000000000000000000) 270794824322841769) 1000000000000000000) 944638336182637648) 1000000000000000000) 515027502377205760)),(OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407807929 1000000000000000000) 942597099574024998) 1000000000000000000) 205846127479365820) 1000000000000000000) 592393377723561443) 1000000000000000000) 721764030073431184) 1000000000000000000) 712636981971479856) 1000000000000000000) 705023170278632780) 1000000000000000000) 869088242247907112) 1000000000000000000) 362425735876444160))]
def graph : Sig := (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13407807926 1000000000000000000) 820848548531182948) 1000000000000000000) 972285442048440741) 1000000000000000000) 519143283795146736) 1000000000000000000) 697013410579662787) 1000000000000000000) 590253070299978014) 1000000000000000000) 454619971204840763) 1000000000000000000) 803599638582391393) 1000000000000000000) 227124725549804032))
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)

theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega

abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩

def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def typeWord (t : Nat) : Sig := bin (t/81) (inputs.getD (t/9 % 9) zero) (inputs.getD (t % 9) zero)
def varsX (m : Nat) : List Sig := if m<512 then vars m else vars m ++ [typeWord (m/512-1)]
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6)
def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1
def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1
def cube6 : Nat → Nat
  | 0 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 726838724 1000000000000000000) 295606890588725814) 1000000000000000000) 84399013568056387) 1000000000000000000) 823382584169080752) 1000000000000000000) 246511603091378769) 1000000000000000000) 339537499843825263) 1000000000000000000) 836454776755850775) 1000000000000000000) 885168074347773953))
  | 1 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 39402006 1000000000000000000) 196394479212279040) 1000000000000000000) 100143613805195531) 1000000000000000000) 359702762863371864) 1000000000000000000) 389254409679350820) 1000000000000000000) 878446827757387836) 1000000000000000000) 599421972888158209))
  | 2 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 2135987 1000000000000000000) 35920910082510813) 1000000000000000000) 795406868310026275) 1000000000000000000) 507365340677800311) 1000000000000000000) 592487860289820116) 1000000000000000000) 580774948926128129))
  | 3 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 115792 1000000000000000000) 89237316195423570) 1000000000000000000) 985008687907853269) 1000000000000000000) 984665640564039457) 1000000000000000000) 584007913129639937))
  | 4 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 6277 1000000000000000000) 101735386680764176) 1000000000000000000) 71790128604879584) 1000000000000000000) 176795969512275969))
  | 5 => (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul 340 1000000000000000000) 282366920938463463) 1000000000000000000) 374607431768211457))
  | 6 => 0x10000000000000001
  | _ => 0x1
def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def supportPairs (t : Nat) (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := if t/81==2 && i==t/9 % 9 then 1 <<< (t % 9) else if t/81==2 && i==t % 9 then 1 <<< (t/9 % 9) else 0
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := graphGoal m
def rawMask (m : Nat) (c : ColumnInfo) : Nat := m % 512+512*(c.1/512)
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (varsX free) (varsX q) (graphGoal q) xs &&
       decide (L ≤ prior q+count))

theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)

def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (graphGoal old) && plainWord (graphGoal old) && (varsX old).all plainWord) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (varsX old) (graphGoal old) (varsX rep) (graphGoal rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (graphGoal rep) L) : Lower u (varsX old) (graphGoal old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (proper_of _ ok.1.2) h

def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2) (q : Nat) :
    Lower u (varsX q) (graphGoal q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he

abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he

abbrev Bits := BitVec 663
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 663 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 663 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 663 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 663 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 663) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 663) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else 0
  (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 663) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 663) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide)]
abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩

def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 663 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 663) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 663 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)

theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

abbrev Packing := Nat × Nat × Nat × Nat × Nat × Nat × Nat × (Nat → Nat)
def emptyPacking : Packing := (0,0,0,0,0,0,0,fun _ => 0)
def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)

def lookupWord (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 16 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none

def lookupShort (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 4 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none

abbrev Forest := Nat × Nat × (Nat → Bits × Bits) × List ColumnInfo × List (List Nat) ×
  (Nat → Packing) × (Nat → Nat → Option (Nat × Nat))
def Forest.mask (g : Forest) : Nat := g.1
def Forest.mode (g : Forest) : Bool := !(g.1.testBit 10)
def Forest.cap (g : Forest) : Nat := g.2.1
def Forest.samples (g : Forest) : Nat → Bits × Bits := g.2.2.1
def Forest.cols (g : Forest) : List ColumnInfo := g.2.2.2.1
def Forest.autos (g : Forest) : List (List Nat) := g.2.2.2.2.1
def Forest.levels (g : Forest) : Nat → Packing := g.2.2.2.2.2.1
def Forest.index (g : Forest) : Nat → Nat → Option (Nat × Nat) := g.2.2.2.2.2.2

def wiresOf (g : Forest) :=
  let ws := rawDecor g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  ws
theorem wires_faithful (g : Forest) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  exact raw_faithful g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)

def targetOf (g : Forest) := chartGoal g.mask
def chartSamples (m : Nat) (v : Nat → Bits) :=
  liftGoal m v
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 663) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 663) (hq : chartSamples m q = 0) :
    properPairs (chartGoal m) (asRow p) (asRow q) := by
  intro i
  simp only [chart_bit,hp,hq,BitVec.getLsbD_allOnes,i.isLt,decide_true,BitVec.getLsbD_zero]
  simp
def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)

def prefixWidth (d : Nat) := 10*(d-1)
def denseRowWidth (d flags : Nat) := flags % 16 + (if d=0 then 0 else 10) + flags/16
def denseRowStart (d raw dict : Nat) :=
  (dict % 65536)*prefixWidth d + (dict/65536)*(raw+d)

def forestRecord (tab : Packing) (raw i : Nat) : Nat :=
  let (_,d,_,dict,flags,_,marker,word) := tab
  let width := 10*d+raw+d
  if marker<1024 then packedAt word (i*width) width else
    let off := denseRowStart d raw dict+i*denseRowWidth d flags
    let pre := packedAt word off (flags % 16)
    let lastBits := if d=0 then 0 else 10
    let last := packedAt word (off+flags % 16) lastBits
    let mask := packedAt word (off+flags % 16+lastBits) (flags/16)
    let base := (dict % 65536)*prefixWidth d
    packedAt word (pre*prefixWidth d) (prefixWidth d) |||
      (last <<< prefixWidth d) ||| (packedAt word (base+mask*(raw+d)) (raw+d) <<< (10*d))

def storedDepth (_g : Forest) (depth : Nat) := depth
def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := forestRecord (g.levels k) raw.length i
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)

def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)
def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more

def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (g.cols[idx]?).bind fun ci =>
    materialize g.mode (varsX (rawMask g.mask ci)) (chosenSteps bank ops paid d) (subcube ci.1 ci.2.1) ci.2.2.2.2

theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool g.mode (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : g.cols[i]? with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (List.mem_of_getElem? e)

def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)

def forceDatum {α : Type} : Nat → (Nat → α) → α
  | 0, next => next 0
  | n+1, next => next (n+1)

def readSortedHints (data : Nat → Nat) (dict cw d gapBits : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | left+1,st,first =>
    forceDatum st fun pos => forceDatum first fun base =>
    forceDatum (packedAt data pos 32) fun head =>
    forceDatum (Nat.log2 (head ^^^ (head+1))) fun ones =>
    forceDatum (base+(ones <<< gapBits)+packedAt data (pos+ones+1) gapBits) fun key =>
    forceDatum (packedAt data (dict+key*(cw+d)) (cw+d)) fun pair =>
      (pair &&& ((1 <<< cw)-1),pair >>> cw) ::
        readSortedHints data dict cw d gapBits left (pos+ones+1+gapBits) (key+1)

def promoteHints {α : Type} (a b : Nat) (xs : List α) : List α :=
  let rec collect : List α → Nat → List α → List α → List α → List α
    | [],_,first,second,other => first ++ second ++ other.reverse
    | x::tail,i,first,second,other =>
      if i=a then collect tail (i+1) [x] second other
      else if i=b then collect tail (i+1) first [x] other
      else collect tail (i+1) first second (x::other)
  collect xs 0 [] [] []

def forestHints (tab : Packing) (raw i : Nat) : List (Nat × Nat) :=
  let (num,d,cw,dict,flags,ow,marker,data) := tab
  if marker<1024 then
    let start := num*(10*d+raw+d)
    let pos := start+num*ow+packedAt data (start+i*ow) ow
    getPairs data cw d (packedAt data pos 6) (pos+6+marker)
  else
    let off := denseRowStart d raw dict + num*denseRowWidth d flags
    let pairs := off+num*ow
    let priority := decide (4096≤marker)
    let pos := pairs+(marker-(if priority then 4096 else 1024))*(cw+d)+packedAt data (off+i*ow) ow
    let n := packedAt data pos 5
    let gap := packedAt data (pos+5) 3
    if !priority || decide (n≤1) then readSortedHints data pairs cw d gap n (pos+8) 0 else
      let width := (n-1).log2+1
      let a := packedAt data (pos+8) width
      let b := if n=2 then 1-a else packedAt data (pos+8+width) width
      let extra := if n=2 then width else 2*width
      let xs := readSortedHints data pairs cw d gap n (pos+8+extra) 0
      promoteHints a b xs

def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst
def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).map fun perm => (stateSet g k pair.1).map (movedWord (perm.map swapRows).reverse)

theorem linkedSet_sound (g : Forest) (k : Nat)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (earlier : ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible g.mode (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  · contradiction
  next valid =>
    cases e : g.autos[pair.2]? with
    | none => simp [e] at h
    | some perm =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst out
      exact rotate_excluded (earlier _ (by omega)) _ (names _ (List.mem_of_getElem? e))

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)

theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible g.mode (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact hT (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h

def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n
theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)
theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩

def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true
def graphValid (g : Forest) (prior : Nat → Nat) :=
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 663) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  g.cols.all (fun c => colCheck g.mask c prior) &&
  g.autos.all (fun p => autoOK (targetOf g) (p.map swapRows))

theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
      (fun _ => by simpa using ih (by omega))
    exact block_at (rows _ hk) i (by omega) (by omega)

def indexedRoot (g : Forest) (k i : Nat) (ws : List Sig) :=
  decide (i < (g.levels k).1) && sameWords (stateSet g k i) ws
theorem root_index {g top prior k i ws} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1

theorem lower_forest {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha

def Known (u : Bool) (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2
def extendKnown (old : List (Nat × Nat)) (L : Nat) (carries : List (Nat × List Nat)) :=
  carries.map (fun v => (v.1,L)) ++ old
theorem extend_ok {u old L m carries} (previous : Known u old)
    (main : Lower u (varsX m) (graphGoal m) L)
    (ok : carries.all (fun v => carryOK v.1 m v.2) = true) :
    Known u (extendKnown old L carries) := by
  intro e he
  rcases List.mem_append.mp he with hx | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact carry_of (List.all_eq_true.mp ok _ hv) main
  · exact previous e h
theorem baseKnown : Known true [] := by simp [Known]
def target (x : Fin 7 → Bool) : Bool := decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 7 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 11 := rfl

theorem noNotReuse {gates : List Gate} (fit : ∀ g ∈ gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (h : ∀ g ∈ gates, g.op ≠ GateOp.not) :
    ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨ops,arity⟩ := fit g hg
  refine ⟨?_,arity⟩
  rcases ops with a | b | c
  · exact Or.inl a
  · exact Or.inr b
  · exact (h g hg c).elim

def sevenInputs : List Sig := vars 127
def sampleSeven (r : Row) (i : Fin 7) : Bool := bit r (sevenInputs.getD i.val zero)
theorem sevenList : List.ofFn (fun i : Fin 7 => sevenInputs.getD i.val zero) = sevenInputs := rfl
theorem sevenSampled (r : Row) : List.ofFn (sampleSeven r) = sevenInputs.map (bit r) := by
  rw [←sevenList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sevenTable : ∀ r : Row, bit r graph = target (sampleSeven r) := by decide +kernel

theorem sevenEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates sevenInputs).getD i zero) =
      (C.wires (List.ofFn (sampleSeven r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sevenSampled]
  rfl

def lowRow (i : Fin 7) : Row := Fin.ofNat 512 (1 <<< ([3, 4, 4, 0, 0, 0, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 7) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([3, 4, 4, 0, 0, 0, 0] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allSevenRequired :
    (∀ i : Fin 7, bit (lowRow i) graph ≠ bit (highRow i) graph) ∧
    (∀ i j : Fin 7, i ≠ j →
      bit (lowRow i) (sevenInputs.getD j.val zero) =
      bit (highRow i) (sevenInputs.getD j.val zero)) := by decide +kernel

theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k sevenInputs.toFinset := by
  have goalEq : (execute C.gates sevenInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (sevenEval C legal C.output r).trans ((computes (sampleSeven r)).trans (sevenTable r).symm)
  have out := get_rep (u:=true) (execute C.gates sevenInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates sevenInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : sevenInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ sevenInputs) : ∃ i : Fin 7, sevenInputs.getD i.val zero = a := by
    rw [←sevenList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = sevenInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run sevenInputs (sevenInputs.getD i.val zero) sub (lowRow i) (highRow i)
        (allSevenRequired.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply allSevenRequired.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨k,hk,eq ▸ run⟩

theorem replaceShort
    (lower : Impossible true graph 9 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 7 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 7 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 11 ≤ gates.length
  · exact ⟨smallCircuit.gates,smallCircuit.output,witnessMonotone,(by simpa only [witnessSize] using big),witnessCorrect⟩
  by_cases mono : ∀ g ∈ gates, g.op ≠ GateOp.not
  · exact ⟨gates,o,noNotReuse fit mono,Nat.le_refl _,correct⟩
  push Not at mono
  obtain ⟨g,hg,hop⟩ := mono
  have lt : gates.countP (fun q => !isNot q) < gates.length := by
    rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [isNot,hop] at eq
  have legal : PEqualNP.MetaComplexity.FanInTwo (Circuit.mk gates o) := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit g hg
  obtain ⟨k,hk,run⟩ := physicalSigned (Circuit.mk gates o) legal correct
  change k ≤ gates.countP (fun q => !isNot q) at hk
  exact (lower k (by omega) run).elim

def g41Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 17 1000000000000000000) 860512070104894301) 1000000000000000000) 372371255110144391) 1000000000000000000) 487303374142219650) 1000000000000000000) 330160861622001335) 1000000000000000000) 529089437135876386) 1000000000000000000) 282383056138681316) 1000000000000000000) 706180962496794151) 1000000000000000000) 836504959424634921) 1000000000000000000) 691692417734732621) 1000000000000000000) 319271426273112906) 1000000000000000000) 252300919257152443)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 33 1000000000000000000) 489555133903317650) 1000000000000000000) 727483557018318351) 1000000000000000000) 39447143517169206) 1000000000000000000) 689437746778068423) 1000000000000000000) 173515801999700205) 1000000000000000000) 60434108958332410) 1000000000000000000) 375566402719767865) 1000000000000000000) 711812997358195389) 1000000000000000000) 85769927574085020) 1000000000000000000) 94615307184764725) 1000000000000000000) 796625452532498672))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 28 1000000000000000000) 66518967307691045) 1000000000000000000) 13726258030226900) 1000000000000000000) 908619587937773736) 1000000000000000000) 233109925406002098) 1000000000000000000) 688569115499234321) 1000000000000000000) 300887659646499211) 1000000000000000000) 966855798209247952) 1000000000000000000) 885936364810140591) 1000000000000000000) 229802370726008404) 1000000000000000000) 930283669857748852) 1000000000000000000) 682187158832668125)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 17520039306253370 1000000000000000000) 468599258988761872) 1000000000000000000) 12053072008117797) 1000000000000000000) 126178099789054704) 1000000000000000000) 903569717918911692) 1000000000000000000) 495454059172879064) 1000000000000000000) 823633568612461296) 1000000000000000000) 293859174992078574) 1000000000000000000) 621546309143381681) 1000000000000000000) 935702126762848425) 1000000000000000000) 176979662805405440))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 33 1000000000000000000) 169522415909089416) 1000000000000000000) 834403759490268155) 1000000000000000000) 619277694835550779) 1000000000000000000) 184584457298002480) 1000000000000000000) 268308954680913288) 1000000000000000000) 810139961400408159) 1000000000000000000) 597193216065474853) 1000000000000000000) 410652067502893425) 1000000000000000000) 998857347221646296) 1000000000000000000) 735789791650066825) 1000000000000000000) 897130278620425966)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 280320628900053927 1000000000000000000) 497588143820189952) 1000000000000000000) 192849152129884754) 1000000000000000000) 18849596624875278) 1000000000000000000) 457115486702587079) 1000000000000000000) 927264946766065037) 1000000000000000000) 178137097799380740) 1000000000000000000) 701746799873257193) 1000000000000000000) 944740946294106910) 1000000000000000000) 971234028205574802) 1000000000000000000) 831674604886487040))),
    (0x0, 0x0)]
def g41C : List ColumnInfo := []
def g41D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g41L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g41D3)
  | _ => emptyPacking
def g41I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g41 : Forest := ⟨41, 3, fun i => (g41Y[i]?).getD (0,0), g41C, [[], [83], [48], [48, 83], [80, 83], [80]], g41L, g41I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g41P3n0 : block g41 3 0 1 = true := by decide +kernel
theorem g41B3 : block g41 3 0 1 = true := g41P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g41T : checkedTables g41 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g41 0 0 0 = true)
  · exact (rfl : block g41 1 0 0 = true)
  · exact (rfl : block g41 2 0 0 = true)
  · exact g41B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g41G : graphValid g41 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low41 : Lower true (varsX 41) (graphGoal 41) 4 := lower_forest (g:=g41) (i:=0) (hints:=3) (before_sound [] baseKnown) g41G g41T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K41 := extendKnown [] 4 [(41,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V41 : Known true K41 := extend_ok (m:=41) baseKnown low41 (by decide +kernel)

def g73Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 17 1000000000000000000) 860512070104894301) 1000000000000000000) 372371255110144391) 1000000000000000000) 487303374142219650) 1000000000000000000) 330160861622001335) 1000000000000000000) 529089437135876386) 1000000000000000000) 282383056138681316) 1000000000000000000) 706180962496794151) 1000000000000000000) 836504959424634921) 1000000000000000000) 691692417734732621) 1000000000000000000) 319271426273112906) 1000000000000000000) 252300919257152443)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 33 1000000000000000000) 489555133903317650) 1000000000000000000) 727483557018318351) 1000000000000000000) 39447143517169206) 1000000000000000000) 689437746778068423) 1000000000000000000) 173515801999700205) 1000000000000000000) 60434108958332410) 1000000000000000000) 375566402719767865) 1000000000000000000) 711812997358195389) 1000000000000000000) 85769927574085020) 1000000000000000000) 94615307184764725) 1000000000000000000) 796625452532498672))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 28 1000000000000000000) 66518967307691045) 1000000000000000000) 13726258030226900) 1000000000000000000) 908619587937773736) 1000000000000000000) 233109925406002098) 1000000000000000000) 688569115499234321) 1000000000000000000) 300887659646499211) 1000000000000000000) 966855798209247952) 1000000000000000000) 885936364810140591) 1000000000000000000) 229802370726008404) 1000000000000000000) 930283669857748852) 1000000000000000000) 682187158832668125)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 17520039306253370 1000000000000000000) 468599258988761872) 1000000000000000000) 12053072008117797) 1000000000000000000) 126178099789054704) 1000000000000000000) 903569717918911692) 1000000000000000000) 495454059172879064) 1000000000000000000) 823633568612461296) 1000000000000000000) 293859174992078574) 1000000000000000000) 621546309143381681) 1000000000000000000) 935702126762848425) 1000000000000000000) 176979662805405440))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 33 1000000000000000000) 169522415909089416) 1000000000000000000) 834403759490268155) 1000000000000000000) 619277694835550779) 1000000000000000000) 184584457298002480) 1000000000000000000) 268308954680913288) 1000000000000000000) 810139961400408159) 1000000000000000000) 597193216065474853) 1000000000000000000) 410652067502893425) 1000000000000000000) 998857347221646296) 1000000000000000000) 735789791650066825) 1000000000000000000) 897130278620425966)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 280320628900053927 1000000000000000000) 497588143820189952) 1000000000000000000) 192849152129884754) 1000000000000000000) 18849596624875278) 1000000000000000000) 457115486702587079) 1000000000000000000) 927264946766065037) 1000000000000000000) 178137097799380740) 1000000000000000000) 701746799873257193) 1000000000000000000) 944740946294106910) 1000000000000000000) 971234028205574802) 1000000000000000000) 831674604886487040)))]
def g73C : List ColumnInfo := []
def g73D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g73L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g73D3)
  | _ => emptyPacking
def g73I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g73 : Forest := ⟨73, 3, fun i => (g73Y[i]?).getD (0,0), g73C, [[], [99], [48], [48, 99], [96, 99], [96]], g73L, g73I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g73P3n0 : block g73 3 0 1 = true := by decide +kernel
theorem g73B3 : block g73 3 0 1 = true := g73P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g73T : checkedTables g73 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g73 0 0 0 = true)
  · exact (rfl : block g73 1 0 0 = true)
  · exact (rfl : block g73 2 0 0 = true)
  · exact g73B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g73G : graphValid g73 (boundsBefore K41) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low73 : Lower true (varsX 73) (graphGoal 73) 4 := lower_forest (g:=g73) (i:=0) (hints:=3) (before_sound K41 V41) g73G g73T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K73 := extendKnown K41 4 [(73,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V73 : Known true K73 := extend_ok (m:=73) V41 low73 (by decide +kernel)

def g81Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 17 1000000000000000000) 860512070104894301) 1000000000000000000) 372371255110144391) 1000000000000000000) 487303374142219650) 1000000000000000000) 330160861622001335) 1000000000000000000) 529089437135876386) 1000000000000000000) 282383056138681316) 1000000000000000000) 706180962496794151) 1000000000000000000) 836504959424634921) 1000000000000000000) 691692417734732621) 1000000000000000000) 319271426273112906) 1000000000000000000) 252300919257152443)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 33 1000000000000000000) 489555133903317650) 1000000000000000000) 727483557018318351) 1000000000000000000) 39447143517169206) 1000000000000000000) 689437746778068423) 1000000000000000000) 173515801999700205) 1000000000000000000) 60434108958332410) 1000000000000000000) 375566402719767865) 1000000000000000000) 711812997358195389) 1000000000000000000) 85769927574085020) 1000000000000000000) 94615307184764725) 1000000000000000000) 796625452532498672))),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 28 1000000000000000000) 66518967307691045) 1000000000000000000) 13726258030226900) 1000000000000000000) 908619587937773736) 1000000000000000000) 233109925406002098) 1000000000000000000) 688569115499234321) 1000000000000000000) 300887659646499211) 1000000000000000000) 966855798209247952) 1000000000000000000) 885936364810140591) 1000000000000000000) 229802370726008404) 1000000000000000000) 930283669857748852) 1000000000000000000) 682187158832668125)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 17520039306253370 1000000000000000000) 468599258988761872) 1000000000000000000) 12053072008117797) 1000000000000000000) 126178099789054704) 1000000000000000000) 903569717918911692) 1000000000000000000) 495454059172879064) 1000000000000000000) 823633568612461296) 1000000000000000000) 293859174992078574) 1000000000000000000) 621546309143381681) 1000000000000000000) 935702126762848425) 1000000000000000000) 176979662805405440))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 33 1000000000000000000) 169522415909089416) 1000000000000000000) 834403759490268155) 1000000000000000000) 619277694835550779) 1000000000000000000) 184584457298002480) 1000000000000000000) 268308954680913288) 1000000000000000000) 810139961400408159) 1000000000000000000) 597193216065474853) 1000000000000000000) 410652067502893425) 1000000000000000000) 998857347221646296) 1000000000000000000) 735789791650066825) 1000000000000000000) 897130278620425966)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 280320628900053927 1000000000000000000) 497588143820189952) 1000000000000000000) 192849152129884754) 1000000000000000000) 18849596624875278) 1000000000000000000) 457115486702587079) 1000000000000000000) 927264946766065037) 1000000000000000000) 178137097799380740) 1000000000000000000) 701746799873257193) 1000000000000000000) 944740946294106910) 1000000000000000000) 971234028205574802) 1000000000000000000) 831674604886487040)))]
def g81C : List ColumnInfo := []
def g81D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g81L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g81D3)
  | _ => emptyPacking
def g81I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g81 : Forest := ⟨81, 3, fun i => (g81Y[i]?).getD (0,0), g81C, [[], [100], [64], [64, 100], [96, 100], [96]], g81L, g81I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g81P3n0 : block g81 3 0 1 = true := by decide +kernel
theorem g81B3 : block g81 3 0 1 = true := g81P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g81T : checkedTables g81 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g81 0 0 0 = true)
  · exact (rfl : block g81 1 0 0 = true)
  · exact (rfl : block g81 2 0 0 = true)
  · exact g81B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g81G : graphValid g81 (boundsBefore K73) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low81 : Lower true (varsX 81) (graphGoal 81) 4 := lower_forest (g:=g81) (i:=0) (hints:=4) (before_sound K73 V73) g81G g81T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K81 := extendKnown K73 4 [(81,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V81 : Known true K81 := extend_ok (m:=81) V73 low81 (by decide +kernel)

def g84Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 17 1000000000000000000) 860512070104894301) 1000000000000000000) 372371255110144391) 1000000000000000000) 487303374142219650) 1000000000000000000) 330160861622001335) 1000000000000000000) 529089437135876386) 1000000000000000000) 282383056138681316) 1000000000000000000) 706180962496794151) 1000000000000000000) 836504959424634921) 1000000000000000000) 691692417734732621) 1000000000000000000) 319271426273112906) 1000000000000000000) 252300919257152443)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 33 1000000000000000000) 489555133903317650) 1000000000000000000) 727483557018318351) 1000000000000000000) 39447143517169206) 1000000000000000000) 689437746778068423) 1000000000000000000) 173515801999700205) 1000000000000000000) 60434108958332410) 1000000000000000000) 375566402719767865) 1000000000000000000) 711812997358195389) 1000000000000000000) 85769927574085020) 1000000000000000000) 94615307184764725) 1000000000000000000) 796625452532498672))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 28 1000000000000000000) 66518967307691045) 1000000000000000000) 13726258030226900) 1000000000000000000) 908619587937773736) 1000000000000000000) 233109925406002098) 1000000000000000000) 688569115499234321) 1000000000000000000) 300887659646499211) 1000000000000000000) 966855798209247952) 1000000000000000000) 885936364810140591) 1000000000000000000) 229802370726008404) 1000000000000000000) 930283669857748852) 1000000000000000000) 682187158832668125)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 17520039306253370 1000000000000000000) 468599258988761872) 1000000000000000000) 12053072008117797) 1000000000000000000) 126178099789054704) 1000000000000000000) 903569717918911692) 1000000000000000000) 495454059172879064) 1000000000000000000) 823633568612461296) 1000000000000000000) 293859174992078574) 1000000000000000000) 621546309143381681) 1000000000000000000) 935702126762848425) 1000000000000000000) 176979662805405440))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 33 1000000000000000000) 169522415909089416) 1000000000000000000) 834403759490268155) 1000000000000000000) 619277694835550779) 1000000000000000000) 184584457298002480) 1000000000000000000) 268308954680913288) 1000000000000000000) 810139961400408159) 1000000000000000000) 597193216065474853) 1000000000000000000) 410652067502893425) 1000000000000000000) 998857347221646296) 1000000000000000000) 735789791650066825) 1000000000000000000) 897130278620425966)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 280320628900053927 1000000000000000000) 497588143820189952) 1000000000000000000) 192849152129884754) 1000000000000000000) 18849596624875278) 1000000000000000000) 457115486702587079) 1000000000000000000) 927264946766065037) 1000000000000000000) 178137097799380740) 1000000000000000000) 701746799873257193) 1000000000000000000) 944740946294106910) 1000000000000000000) 971234028205574802) 1000000000000000000) 831674604886487040)))]
def g84C : List ColumnInfo := []
def g84D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g84L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g84D3)
  | _ => emptyPacking
def g84I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g84 : Forest := ⟨84, 3, fun i => (g84Y[i]?).getD (0,0), g84C, [[], [100], [66], [66, 100], [98, 100], [98]], g84L, g84I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g84P3n0 : block g84 3 0 1 = true := by decide +kernel
theorem g84B3 : block g84 3 0 1 = true := g84P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g84T : checkedTables g84 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g84 0 0 0 = true)
  · exact (rfl : block g84 1 0 0 = true)
  · exact (rfl : block g84 2 0 0 = true)
  · exact g84B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g84G : graphValid g84 (boundsBefore K81) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low84 : Lower true (varsX 84) (graphGoal 84) 4 := lower_forest (g:=g84) (i:=0) (hints:=33686528) (before_sound K81 V81) g84G g84T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K84 := extendKnown K81 4 [(84,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V84 : Known true K84 := extend_ok (m:=84) V81 low84 (by decide +kernel)

def g29Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 16 1000000000000000000) 659805376316329978) 1000000000000000000) 591035372413664096) 1000000000000000000) 261266172519213287) 1000000000000000000) 282755089412118892) 1000000000000000000) 804444769093128393) 1000000000000000000) 927264867490702740) 1000000000000000000) 793160393589446645) 1000000000000000000) 830689499967516607) 1000000000000000000) 628385364441641352) 1000000000000000000) 659152338792567500) 1000000000000000000) 789961361660032951)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 297836123518377962 1000000000000000000) 15511475681483759) 1000000000000000000) 698530944898862605) 1000000000000000000) 690120117280595273) 1000000000000000000) 55581448236466145) 1000000000000000000) 119911048071326090) 1000000000000000000) 511084154662508461) 1000000000000000000) 923279517513693499) 1000000000000000000) 555332138914380791) 1000000000000000000) 638752308080368096) 1000000000000000000) 308621028727258880))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 27 1000000000000000000) 165988946966267802) 1000000000000000000) 927724346007866679) 1000000000000000000) 489091686720518963) 1000000000000000000) 947555596248590266) 1000000000000000000) 645085614467173327) 1000000000000000000) 34549018160515280) 1000000000000000000) 32090371528737323) 1000000000000000000) 381574770217301855) 1000000000000000000) 682322080756189953) 1000000000000000000) 435194354247339798) 1000000000000000000) 585432490634828506)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 973521756263346041) 1000000000000000000) 408147139351063032) 1000000000000000000) 710764952245104070) 1000000000000000000) 723002444929104355) 1000000000000000000) 798805126639720766) 1000000000000000000) 655315982659276642) 1000000000000000000) 255312619989597499) 1000000000000000000) 306710092029693174) 1000000000000000000) 633165246784940095) 1000000000000000000) 9882712070723963) 1000000000000000000) 449435981304758272))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 29 1000000000000000000) 867579007990537529) 1000000000000000000) 185730082074947343) 1000000000000000000) 747675390372283280) 1000000000000000000) 804218583720825762) 1000000000000000000) 775536117563356309) 1000000000000000000) 833564942618467075) 1000000000000000000) 836386651570269211) 1000000000000000000) 894659553995818062) 1000000000000000000) 324762950665645307) 1000000000000000000) 920462301078566960) 1000000000000000000) 875696495228347363)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4544688200216 1000000000000000000) 327012478347814438) 1000000000000000000) 946338427232072327) 1000000000000000000) 588517783036972822) 1000000000000000000) 968007339541288610) 1000000000000000000) 625720212038446481) 1000000000000000000) 215923513526866671) 1000000000000000000) 198702056269432586) 1000000000000000000) 386675905146990858) 1000000000000000000) 447942589336491158) 1000000000000000000) 775812694894182400))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 371995844169064546) 1000000000000000000) 569079348927949188) 1000000000000000000) 910407900516073049) 1000000000000000000) 850504660032591029) 1000000000000000000) 804565292830531262) 1000000000000000000) 53053621668333175) 1000000000000000000) 292765207241191124) 1000000000000000000) 431006175602807525) 1000000000000000000) 220432033747465737) 1000000000000000000) 46206597831975745) 1000000000000000000) 15318730210344188)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4562371000303 1000000000000000000) 200739591338791505) 1000000000000000000) 561792257865045627) 1000000000000000000) 529018408629329344) 1000000000000000000) 651012196775623947) 1000000000000000000) 14760229550121674) 1000000000000000000) 962162549109848704) 1000000000000000000) 871423810703560556) 1000000000000000000) 64036483609080495) 1000000000000000000) 918890880791902638) 1000000000000000000) 582916319910297600))),
    (0x0, 0x0),
    (0x0, 0x0)]
def g29C : List ColumnInfo := []
def g29D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g29L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g29D3)
  | _ => emptyPacking
def g29I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g29 : Forest := ⟨29, 3, fun i => (g29Y[i]?).getD (0,0), g29C, [[], [64, 50]], g29L, g29I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29P3n0 : block g29 3 0 1 = true := by decide +kernel
theorem g29B3 : block g29 3 0 1 = true := g29P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29T : checkedTables g29 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g29 0 0 0 = true)
  · exact (rfl : block g29 1 0 0 = true)
  · exact (rfl : block g29 2 0 0 = true)
  · exact g29B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29G : graphValid g29 (boundsBefore K84) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low29 : Lower true (varsX 29) (graphGoal 29) 4 := lower_forest (g:=g29) (i:=0) (hints:=1027) (before_sound K84 V84) g29G g29T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K29 := extendKnown K84 4 [(29,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V29 : Known true K29 := extend_ok (m:=29) V84 low29 (by decide +kernel)

def g53Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 18 1000000000000000000) 460865416999176462) 1000000000000000000) 763039196458384539) 1000000000000000000) 100321974953722831) 1000000000000000000) 853863747726942556) 1000000000000000000) 891411771157250382) 1000000000000000000) 459942150462670604) 1000000000000000000) 662691246950467904) 1000000000000000000) 839412689153194078) 1000000000000000000) 723345944381278255) 1000000000000000000) 649330970013385608) 1000000000000000000) 983470698055712189)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 297836123518377962 1000000000000000000) 15511475681483759) 1000000000000000000) 698530944898862605) 1000000000000000000) 690120117280595273) 1000000000000000000) 55581448236466145) 1000000000000000000) 119911048071326090) 1000000000000000000) 511084154662508461) 1000000000000000000) 923279517513693499) 1000000000000000000) 555332138914380791) 1000000000000000000) 638752308080368096) 1000000000000000000) 308621028727258880))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 25 1000000000000000000) 965282253177703480) 1000000000000000000) 146388463311386384) 1000000000000000000) 263054485097512600) 1000000000000000000) 900149824038707823) 1000000000000000000) 920440946424425334) 1000000000000000000) 679430829512536704) 1000000000000000000) 119069802621389817) 1000000000000000000) 375759310760183541) 1000000000000000000) 619015027463098684) 1000000000000000000) 775075266766794393) 1000000000000000000) 123092933037709014)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 973521773946417008) 1000000000000000000) 658210803562386473) 1000000000000000000) 766185930871009752) 1000000000000000000) 797113274425098990) 1000000000000000000) 144713567030312086) 1000000000000000000) 367268254341780305) 1000000000000000000) 726788657350112629) 1000000000000000000) 105807445381611461) 1000000000000000000) 686246613870912789) 1000000000000000000) 660589745974571470) 1000000000000000000) 332319062250422272))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 31 1000000000000000000) 68285701779101851) 1000000000000000000) 967065964771427638) 1000000000000000000) 973712591995289643) 1000000000000000000) 851624355930708205) 1000000000000000000) 500180785606104302) 1000000000000000000) 188683131266445651) 1000000000000000000) 749407220477616717) 1000000000000000000) 900475013452936376) 1000000000000000000) 388070003958736576) 1000000000000000000) 580581388559112366) 1000000000000000000) 338036052825466855)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4544618854839 1000000000000000000) 984855365939142582) 1000000000000000000) 314748541041382501) 1000000000000000000) 384305583705615981) 1000000000000000000) 264690051539756879) 1000000000000000000) 960183144306358231) 1000000000000000000) 555251058478394062) 1000000000000000000) 846548733315111338) 1000000000000000000) 202154017432928220) 1000000000000000000) 429704522536868227) 1000000000000000000) 376271976929689600))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 36 1000000000000000000) 171289150380500223) 1000000000000000000) 787743466231468893) 1000000000000000000) 684370698893066686) 1000000000000000000) 803098887822708587) 1000000000000000000) 79920624787783269) 1000000000000000000) 697935433020354599) 1000000000000000000) 379744638333843618) 1000000000000000000) 425190716145689211) 1000000000000000000) 157124980454374468) 1000000000000000000) 386087510351430339) 1000000000000000000) 552979172613224696)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4562440345679 1000000000000000000) 542896703747463362) 1000000000000000000) 193382144055735453) 1000000000000000000) 733230607960686186) 1000000000000000000) 354329484777155677) 1000000000000000000) 680297297282209924) 1000000000000000000) 622835004158321313) 1000000000000000000) 223577133657881804) 1000000000000000000) 248558371323143133) 1000000000000000000) 937128947591525569) 1000000000000000000) 982457037874790400))),
    (0x0, 0x0)]
def g53C : List ColumnInfo := []
def g53D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g53L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g53D3)
  | _ => emptyPacking
def g53I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g53 : Forest := ⟨53, 3, fun i => (g53Y[i]?).getD (0,0), g53C, [[], [64, 82]], g53L, g53I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53P3n0 : block g53 3 0 1 = true := by decide +kernel
theorem g53B3 : block g53 3 0 1 = true := g53P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53T : checkedTables g53 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g53 0 0 0 = true)
  · exact (rfl : block g53 1 0 0 = true)
  · exact (rfl : block g53 2 0 0 = true)
  · exact g53B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53G : graphValid g53 (boundsBefore K29) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low53 : Lower true (varsX 53) (graphGoal 53) 4 := lower_forest (g:=g53) (i:=0) (hints:=1028) (before_sound K29 V29) g53G g53T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K53 := extendKnown K29 4 [(53,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V53 : Known true K53 := extend_ok (m:=53) V29 low53 (by decide +kernel)

def g57Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 28 1000000000000000000) 535875448881596570) 1000000000000000000) 406234756207569247) 1000000000000000000) 232300470568293346) 1000000000000000000) 837257289396068669) 1000000000000000000) 988466908926903423) 1000000000000000000) 987648634563199252) 1000000000000000000) 159861392415202286) 1000000000000000000) 202299648619454452) 1000000000000000000) 744764374435000539) 1000000000000000000) 793021023525535437) 1000000000000000000) 302739657130172271)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 1165703577802470 1000000000000000000) 878489205180409180) 1000000000000000000) 850428839451547448) 1000000000000000000) 110608186119614610) 1000000000000000000) 650644631099049030) 1000000000000000000) 573252315760050138) 1000000000000000000) 388446369819138832) 1000000000000000000) 629991131368124033) 1000000000000000000) 410220771204088171) 1000000000000000000) 156478649750665391) 1000000000000000000) 314355711727894016))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 32 1000000000000000000) 205843682464794029) 1000000000000000000) 592338438764448231) 1000000000000000000) 784486095392037110) 1000000000000000000) 603728699318397711) 1000000000000000000) 535540080941124599) 1000000000000000000) 251152002262928289) 1000000000000000000) 839213644983036700) 1000000000000000000) 963225325213557518) 1000000000000000000) 845797063010630530) 1000000000000000000) 475063097417270965) 1000000000000000000) 984719298073422773)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 596840231834882053 1000000000000000000) 6118637868716833) 1000000000000000000) 298871777917760263) 1000000000000000000) 861419293788115542) 1000000000000000000) 428094316280104283) 1000000000000000000) 221666417037919361) 1000000000000000000) 946282460514481893) 1000000000000000000) 84393840064107010) 1000000000000000000) 696876038879678572) 1000000000000000000) 149416595182065340) 1000000000000000000) 206012601078644736))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 119352098919915515) 1000000000000000000) 412973521237313145) 1000000000000000000) 925922640108283816) 1000000000000000000) 472569949912818311) 1000000000000000000) 940592335934329890) 1000000000000000000) 601891535173165246) 1000000000000000000) 374783140637365159) 1000000000000000000) 425528820666850380) 1000000000000000000) 317485670850196928) 1000000000000000000) 316577838041743960) 1000000000000000000) 765487352079158726)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 674517652324334664) 1000000000000000000) 80644678572817853) 1000000000000000000) 173931561823415548) 1000000000000000000) 10132198951529405) 1000000000000000000) 182810893451001827) 1000000000000000000) 264972973988141650) 1000000000000000000) 416553067302839306) 1000000000000000000) 402932179603388566) 1000000000000000000) 185216976670405103) 1000000000000000000) 996322099199131311) 1000000000000000000) 490425875781910528))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 34 1000000000000000000) 78276454701119263) 1000000000000000000) 870962766599590570) 1000000000000000000) 841723659077620663) 1000000000000000000) 545805949278769671) 1000000000000000000) 508536597274910913) 1000000000000000000) 161102700068912492) 1000000000000000000) 736842345272748137) 1000000000000000000) 65738425516671328) 1000000000000000000) 81017822487992770) 1000000000000000000) 618962114708972766) 1000000000000000000) 332668094473040376)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4455491419 1000000000000000000) 230904882140176426) 1000000000000000000) 991148116216023554) 1000000000000000000) 234511261746283466) 1000000000000000000) 833049534117398811) 1000000000000000000) 967318386423870808) 1000000000000000000) 673806438393799343) 1000000000000000000) 840935373197871385) 1000000000000000000) 869600917721209136) 1000000000000000000) 376021826815212682) 1000000000000000000) 570112826410532864))),
    (0x0, 0x0)]
def g57C : List ColumnInfo := [(16,0,41,0,4)]
def g57D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g57L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g57D4)
  | _ => emptyPacking
def g57I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g57 : Forest := ⟨57, 4, fun i => (g57Y[i]?).getD (0,0), g57C, [[], [83]], g57L, g57I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57P4n0 : block g57 4 0 1 = true := by decide +kernel
theorem g57B4 : block g57 4 0 1 = true := g57P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57T : checkedTables g57 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g57 0 0 0 = true)
  · exact (rfl : block g57 1 0 0 = true)
  · exact (rfl : block g57 2 0 0 = true)
  · exact (rfl : block g57 3 0 0 = true)
  · exact g57B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57G : graphValid g57 (boundsBefore K53) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low57 : Lower true (varsX 57) (graphGoal 57) 5 := lower_forest (g:=g57) (i:=0) (hints:=3) (before_sound K53 V53) g57G g57T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K57 := extendKnown K53 5 [(57,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V57 : Known true K57 := extend_ok (m:=57) V53 low57 (by decide +kernel)

def g77Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 14 1000000000000000000) 155591758106618771) 1000000000000000000) 146399918433676083) 1000000000000000000) 272715981463011660) 1000000000000000000) 242104009700412017) 1000000000000000000) 395853663483424533) 1000000000000000000) 159227275413240573) 1000000000000000000) 906072974190218456) 1000000000000000000) 934999038291540397) 1000000000000000000) 818268941648858535) 1000000000000000000) 487876570725265610) 1000000000000000000) 630492900781109079)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 675683351455313920) 1000000000000000000) 967123191712548163) 1000000000000000000) 358567413772490200) 1000000000000000000) 430537402042088980) 1000000000000000000) 300477903169973830) 1000000000000000000) 992569076263308088) 1000000000000000000) 680901800697367511) 1000000000000000000) 477558105505214496) 1000000000000000000) 948681029672638495) 1000000000000000000) 306567494082312507) 1000000000000000000) 993537119919537664))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 16 1000000000000000000) 28024530342944005) 1000000000000000000) 425024246268818422) 1000000000000000000) 329953545148595213) 1000000000000000000) 184181259660783977) 1000000000000000000) 368850179817210847) 1000000000000000000) 69177973219224776) 1000000000000000000) 803701674479929893) 1000000000000000000) 37512138594654207) 1000000000000000000) 53489701126220775) 1000000000000000000) 631775588016967410) 1000000000000000000) 978441697180726682)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 271357879721061708) 1000000000000000000) 333646814500353372) 1000000000000000000) 132365480952253774) 1000000000000000000) 725656788427818343) 1000000000000000000) 377999501088350868) 1000000000000000000) 762645350480164420) 1000000000000000000) 788446693361899288) 1000000000000000000) 217530981932770757) 1000000000000000000) 458180496867583252) 1000000000000000000) 829294011461440944) 1000000000000000000) 644062368090554368))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 21 1000000000000000000) 495528225273013689) 1000000000000000000) 518607283547434052) 1000000000000000000) 377087231110499187) 1000000000000000000) 775046829545070100) 1000000000000000000) 490000007511866883) 1000000000000000000) 686234010812698649) 1000000000000000000) 264777479325887286) 1000000000000000000) 456850391479746530) 1000000000000000000) 20334318800118516) 1000000000000000000) 851960718508736667) 1000000000000000000) 994452182667610083)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 8702131 1000000000000000000) 678185361097930032) 1000000000000000000) 83967086164484421) 1000000000000000000) 4364279808098209) 1000000000000000000) 896158299871323044) 1000000000000000000) 554623668723484122) 1000000000000000000) 673191028199987889) 1000000000000000000) 343439326900777092) 1000000000000000000) 550526564292424236) 1000000000000000000) 594484417630498462) 1000000000000000000) 270644751614083072))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 36 1000000000000000000) 474990403163615563) 1000000000000000000) 747601906228572764) 1000000000000000000) 834987740595167611) 1000000000000000000) 311664829228045780) 1000000000000000000) 273972138182157394) 1000000000000000000) 965839593260572272) 1000000000000000000) 445807081643578775) 1000000000000000000) 276955193904657003) 1000000000000000000) 902100394619016438) 1000000000000000000) 3152856842351070) 1000000000000000000) 778042553864550908)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4446806250 1000000000000000000) 772365106541462632) 1000000000000000000) 786487008777005964) 1000000000000000000) 460174982483620146) 1000000000000000000) 234934427813076397) 1000000000000000000) 129175465592635193) 1000000000000000000) 62356523309211041) 1000000000000000000) 26430625881696197) 1000000000000000000) 982915535815319839) 1000000000000000000) 813885332026099207) 1000000000000000000) 555356271193358336)))]
def g77C : List ColumnInfo := [(4,0,73,0,4)]
def g77D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g77L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g77D4)
  | _ => emptyPacking
def g77I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g77 : Forest := ⟨77, 4, fun i => (g77Y[i]?).getD (0,0), g77C, [[], [48]], g77L, g77I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g77P4n0 : block g77 4 0 1 = true := by decide +kernel
theorem g77B4 : block g77 4 0 1 = true := g77P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g77T : checkedTables g77 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g77 0 0 0 = true)
  · exact (rfl : block g77 1 0 0 = true)
  · exact (rfl : block g77 2 0 0 = true)
  · exact (rfl : block g77 3 0 0 = true)
  · exact g77B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g77G : graphValid g77 (boundsBefore K57) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low77 : Lower true (varsX 77) (graphGoal 77) 5 := lower_forest (g:=g77) (i:=0) (hints:=1539) (before_sound K57 V57) g77G g77T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K77 := extendKnown K57 5 [(77,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V77 : Known true K77 := extend_ok (m:=77) V57 low77 (by decide +kernel)

def g85Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 27 1000000000000000000) 123735338973708354) 1000000000000000000) 618703728434970012) 1000000000000000000) 208410025666336921) 1000000000000000000) 846180613062318743) 1000000000000000000) 733954423802912400) 1000000000000000000) 617360108296070286) 1000000000000000000) 158318386699153246) 1000000000000000000) 923892114752535228) 1000000000000000000) 794463768030333369) 1000000000000000000) 200820662019285414) 1000000000000000000) 815496787728185005)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4557989456039 1000000000000000000) 881759998328668467) 1000000000000000000) 551990653469426630) 1000000000000000000) 892974600160733686) 1000000000000000000) 495624854746704993) 1000000000000000000) 703170643080586593) 1000000000000000000) 794564286211899700) 1000000000000000000) 610202524137102051) 1000000000000000000) 186187821955355665) 1000000000000000000) 339866831482294951) 1000000000000000000) 86250667900140544))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 32 1000000000000000000) 548482406768450025) 1000000000000000000) 542444474121964014) 1000000000000000000) 650092030799604306) 1000000000000000000) 215416735674782492) 1000000000000000000) 480745308563494880) 1000000000000000000) 740832129955284343) 1000000000000000000) 389982064038983896) 1000000000000000000) 308670537703042274) 1000000000000000000) 553356521636400043) 1000000000000000000) 40984794423142497) 1000000000000000000) 778596145273822006)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4562436266539 1000000000000000000) 758067642381790200) 1000000000000000000) 950973929317074656) 1000000000000000000) 210527353097298603) 1000000000000000000) 102879280722485388) 1000000000000000000) 665637246456277115) 1000000000000000000) 411433471083201258) 1000000000000000000) 238993006078048930) 1000000000000000000) 49984634341914143) 1000000000000000000) 15462122785276408) 1000000000000000000) 561439647281971200))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 10641523306603707) 1000000000000000000) 989797224951626941) 1000000000000000000) 246544256657928707) 1000000000000000000) 28578624650090818) 1000000000000000000) 805100268391391722) 1000000000000000000) 796190165556975738) 1000000000000000000) 947381352946675446) 1000000000000000000) 723688811846311437) 1000000000000000000) 869207156301818900) 1000000000000000000) 838667300153922733) 1000000000000000000) 37992739768049607)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4667376751827505 1000000000000000000) 712718222563943173) 1000000000000000000) 42379422030121668) 1000000000000000000) 887736391563882972) 1000000000000000000) 882677719864233078) 1000000000000000000) 496820819646080555) 1000000000000000000) 765134999550090301) 1000000000000000000) 668614967118277927) 1000000000000000000) 895305307031184806) 1000000000000000000) 420693523603897935) 1000000000000000000) 336721549600227328))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 751330190413325463) 1000000000000000000) 498724653118953367) 1000000000000000000) 655818032082241088) 1000000000000000000) 378572328081261352) 1000000000000000000) 350637533548923965) 1000000000000000000) 349523770694621967) 1000000000000000000) 368422669118334430) 1000000000000000000) 840461101480788929) 1000000000000000000) 733650894537727362) 1000000000000000000) 604833412519240341) 1000000000000000000) 629749092471006200)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 779393793871365849) 1000000000000000000) 823459905477809195) 1000000000000000000) 396528158844588941) 1000000000000000000) 42064961416164231) 1000000000000000000) 861985140974672380) 1000000000000000000) 744519317586489103) 1000000000000000000) 498239539292468908) 1000000000000000000) 661726329116598164) 1000000000000000000) 792634399933241774) 1000000000000000000) 790168170391485784) 1000000000000000000) 802866790632783872)))]
def g85C : List ColumnInfo := [(1,0,84,0,4)]
def g85D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g85L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g85D4)
  | _ => emptyPacking
def g85I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g85 : Forest := ⟨85, 4, fun i => (g85Y[i]?).getD (0,0), g85C, [[], [100], [32], [32, 100]], g85L, g85I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P4n0 : block g85 4 0 1 = true := by decide +kernel
theorem g85B4 : block g85 4 0 1 = true := g85P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85T : checkedTables g85 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g85 0 0 0 = true)
  · exact (rfl : block g85 1 0 0 = true)
  · exact (rfl : block g85 2 0 0 = true)
  · exact (rfl : block g85 3 0 0 = true)
  · exact g85B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85G : graphValid g85 (boundsBefore K77) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low85 : Lower true (varsX 85) (graphGoal 85) 5 := lower_forest (g:=g85) (i:=0) (hints:=1028) (before_sound K77 V77) g85G g85T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K85 := extendKnown K77 5 [(85,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V85 : Known true K85 := extend_ok (m:=85) V77 low85 (by decide +kernel)

def g89Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 36 1000000000000000000) 701219817287183304) 1000000000000000000) 663377044958214595) 1000000000000000000) 829586531280933131) 1000000000000000000) 491176801950530603) 1000000000000000000) 590357641035389055) 1000000000000000000) 180179677570268897) 1000000000000000000) 546634948071543910) 1000000000000000000) 665294020099637323) 1000000000000000000) 375681319224492462) 1000000000000000000) 325524233711612402) 1000000000000000000) 667589446567378607)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4346833 1000000000000000000) 333212421939445866) 1000000000000000000) 797066454815100340) 1000000000000000000) 200701420090847082) 1000000000000000000) 29919114785900078) 1000000000000000000) 587451091498900968) 1000000000000000000) 251824896563901565) 1000000000000000000) 549979267333275607) 1000000000000000000) 897227562866458023) 1000000000000000000) 927346622963150519) 1000000000000000000) 508773400761859072))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 27 1000000000000000000) 759740167611712550) 1000000000000000000) 520107815860341722) 1000000000000000000) 839503777992306201) 1000000000000000000) 392918641230676562) 1000000000000000000) 552543699947256553) 1000000000000000000) 459422345318185037) 1000000000000000000) 695823783352788564) 1000000000000000000) 437969585029491227) 1000000000000000000) 262747746039320496) 1000000000000000000) 478633008576979003) 1000000000000000000) 852549815854225205)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4667381202984838 1000000000000000000) 922238288556510773) 1000000000000000000) 238429152692870034) 1000000000000000000) 405990564591294971) 1000000000000000000) 519851260625913552) 1000000000000000000) 46738514520672045) 1000000000000000000) 633829080985293424) 1000000000000000000) 847384716392500414) 1000000000000000000) 656329682284201308) 1000000000000000000) 23635437870029912) 1000000000000000000) 320683929743917056))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 33 1000000000000000000) 221899284149866232) 1000000000000000000) 967460566690004649) 1000000000000000000) 435956003850630602) 1000000000000000000) 206080530205984888) 1000000000000000000) 876898659775153395) 1000000000000000000) 514780380919876433) 1000000000000000000) 253223072260480114) 1000000000000000000) 852987859172760390) 1000000000000000000) 578598380704739354) 1000000000000000000) 276315514307759239) 1000000000000000000) 111946410348452806)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4671934736936712 1000000000000000000) 261265798953165773) 1000000000000000000) 797303620684447959) 1000000000000000000) 580009571633769577) 1000000000000000000) 348383459825037993) 1000000000000000000) 612540371227766181) 1000000000000000000) 307874389198088436) 1000000000000000000) 728838223922104371) 1000000000000000000) 184265566120082447) 1000000000000000000) 833213732123042366) 1000000000000000000) 914198816738508800))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 751330190413325463) 1000000000000000000) 498724653118953367) 1000000000000000000) 655818032082241088) 1000000000000000000) 378572328081261352) 1000000000000000000) 350637533548923965) 1000000000000000000) 349523770694621967) 1000000000000000000) 368422669118334430) 1000000000000000000) 840461101480788929) 1000000000000000000) 733650894537727362) 1000000000000000000) 604833412519240341) 1000000000000000000) 629749092471006200)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 779393793871365849) 1000000000000000000) 823459905477809195) 1000000000000000000) 396528158844588941) 1000000000000000000) 42064961416164231) 1000000000000000000) 861985140974672380) 1000000000000000000) 744519317586489103) 1000000000000000000) 498239539292468908) 1000000000000000000) 661726329116598164) 1000000000000000000) 792634399933241774) 1000000000000000000) 790168170391485784) 1000000000000000000) 802866790632783872)))]
def g89C : List ColumnInfo := [(8,0,81,0,4)]
def g89D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g89L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g89D4)
  | _ => emptyPacking
def g89I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g89 : Forest := ⟨89, 4, fun i => (g89Y[i]?).getD (0,0), g89C, [[], [67], [96], [96, 67]], g89L, g89I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g89P4n0 : block g89 4 0 1 = true := by decide +kernel
theorem g89B4 : block g89 4 0 1 = true := g89P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g89T : checkedTables g89 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g89 0 0 0 = true)
  · exact (rfl : block g89 1 0 0 = true)
  · exact (rfl : block g89 2 0 0 = true)
  · exact (rfl : block g89 3 0 0 = true)
  · exact g89B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g89G : graphValid g89 (boundsBefore K85) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low89 : Lower true (varsX 89) (graphGoal 89) 5 := lower_forest (g:=g89) (i:=0) (hints:=3) (before_sound K85 V85) g89G g89T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K89 := extendKnown K85 5 [(89,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V89 : Known true K89 := extend_ok (m:=89) V85 low89 (by decide +kernel)

def g92Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 14 1000000000000000000) 155591758106618771) 1000000000000000000) 146399918433676083) 1000000000000000000) 272715981463011660) 1000000000000000000) 242104009700412017) 1000000000000000000) 395853663483424533) 1000000000000000000) 159227275413240573) 1000000000000000000) 906072974190218456) 1000000000000000000) 934999038291540397) 1000000000000000000) 818268941648858535) 1000000000000000000) 487876570725265610) 1000000000000000000) 630492900781109079)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 675683351455313920) 1000000000000000000) 967123191712548163) 1000000000000000000) 358567413772490200) 1000000000000000000) 430537402042088980) 1000000000000000000) 300477903169973830) 1000000000000000000) 992569076263308088) 1000000000000000000) 680901800697367511) 1000000000000000000) 477558105505214496) 1000000000000000000) 948681029672638495) 1000000000000000000) 306567494082312507) 1000000000000000000) 993537119919537664))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 16 1000000000000000000) 28024530342944005) 1000000000000000000) 425024246268818422) 1000000000000000000) 329953545148595213) 1000000000000000000) 184181259660783977) 1000000000000000000) 368850179817210847) 1000000000000000000) 69177973219224776) 1000000000000000000) 803701674479929893) 1000000000000000000) 37512138594654207) 1000000000000000000) 53489701126220775) 1000000000000000000) 631775588016967410) 1000000000000000000) 978441697180726682)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 271357879721061708) 1000000000000000000) 333646814500353372) 1000000000000000000) 132365480952253774) 1000000000000000000) 725656788427818343) 1000000000000000000) 377999501088350868) 1000000000000000000) 762645350480164420) 1000000000000000000) 788446693361899288) 1000000000000000000) 217530981932770757) 1000000000000000000) 458180496867583252) 1000000000000000000) 829294011461440944) 1000000000000000000) 644062368090554368))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 21 1000000000000000000) 495528225273013689) 1000000000000000000) 518607283547434052) 1000000000000000000) 377087231110499187) 1000000000000000000) 775046829545070100) 1000000000000000000) 490000007511866883) 1000000000000000000) 686234010812698649) 1000000000000000000) 264777479325887286) 1000000000000000000) 456850391479746530) 1000000000000000000) 20334318800118516) 1000000000000000000) 851960718508736667) 1000000000000000000) 994452182667610083)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 8702131 1000000000000000000) 678185361097930032) 1000000000000000000) 83967086164484421) 1000000000000000000) 4364279808098209) 1000000000000000000) 896158299871323044) 1000000000000000000) 554623668723484122) 1000000000000000000) 673191028199987889) 1000000000000000000) 343439326900777092) 1000000000000000000) 550526564292424236) 1000000000000000000) 594484417630498462) 1000000000000000000) 270644751614083072))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 36 1000000000000000000) 474990403163615563) 1000000000000000000) 747601906228572764) 1000000000000000000) 834987740595167611) 1000000000000000000) 311664829228045780) 1000000000000000000) 273972138182157394) 1000000000000000000) 965839593260572272) 1000000000000000000) 445807081643578775) 1000000000000000000) 276955193904657003) 1000000000000000000) 902100394619016438) 1000000000000000000) 3152856842351070) 1000000000000000000) 778042553864550908)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4446806250 1000000000000000000) 772365106541462632) 1000000000000000000) 786487008777005964) 1000000000000000000) 460174982483620146) 1000000000000000000) 234934427813076397) 1000000000000000000) 129175465592635193) 1000000000000000000) 62356523309211041) 1000000000000000000) 26430625881696197) 1000000000000000000) 982915535815319839) 1000000000000000000) 813885332026099207) 1000000000000000000) 555356271193358336)))]
def g92C : List ColumnInfo := [(8,0,84,0,4)]
def g92D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g92L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g92D4)
  | _ => emptyPacking
def g92I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g92 : Forest := ⟨92, 4, fun i => (g92Y[i]?).getD (0,0), g92C, [[], [66]], g92L, g92I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g92P4n0 : block g92 4 0 1 = true := by decide +kernel
theorem g92B4 : block g92 4 0 1 = true := g92P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g92T : checkedTables g92 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g92 0 0 0 = true)
  · exact (rfl : block g92 1 0 0 = true)
  · exact (rfl : block g92 2 0 0 = true)
  · exact (rfl : block g92 3 0 0 = true)
  · exact g92B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g92G : graphValid g92 (boundsBefore K89) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low92 : Lower true (varsX 92) (graphGoal 92) 5 := lower_forest (g:=g92) (i:=0) (hints:=33711104) (before_sound K89 V89) g92G g92T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K92 := extendKnown K89 5 [(92,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V92 : Known true K92 := extend_ok (m:=92) V89 low92 (by decide +kernel)

def g101Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 16 1000000000000000000) 659805376316329978) 1000000000000000000) 591035372413664096) 1000000000000000000) 261266172519213287) 1000000000000000000) 282755089412118892) 1000000000000000000) 804444769093128393) 1000000000000000000) 927264867490702740) 1000000000000000000) 793160393589446645) 1000000000000000000) 830689499967516607) 1000000000000000000) 628385364441641352) 1000000000000000000) 659152338792567500) 1000000000000000000) 789961361660032951)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 297836123518377962 1000000000000000000) 15511475681483759) 1000000000000000000) 698530944898862605) 1000000000000000000) 690120117280595273) 1000000000000000000) 55581448236466145) 1000000000000000000) 119911048071326090) 1000000000000000000) 511084154662508461) 1000000000000000000) 923279517513693499) 1000000000000000000) 555332138914380791) 1000000000000000000) 638752308080368096) 1000000000000000000) 308621028727258880))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 27 1000000000000000000) 165988946966267802) 1000000000000000000) 927724346007866679) 1000000000000000000) 489091686720518963) 1000000000000000000) 947555596248590266) 1000000000000000000) 645085614467173327) 1000000000000000000) 34549018160515280) 1000000000000000000) 32090371528737323) 1000000000000000000) 381574770217301855) 1000000000000000000) 682322080756189953) 1000000000000000000) 435194354247339798) 1000000000000000000) 585432490634828506)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 973521756263346041) 1000000000000000000) 408147139351063032) 1000000000000000000) 710764952245104070) 1000000000000000000) 723002444929104355) 1000000000000000000) 798805126639720766) 1000000000000000000) 655315982659276642) 1000000000000000000) 255312619989597499) 1000000000000000000) 306710092029693174) 1000000000000000000) 633165246784940095) 1000000000000000000) 9882712070723963) 1000000000000000000) 449435981304758272))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 29 1000000000000000000) 867579007990537529) 1000000000000000000) 185730082074947343) 1000000000000000000) 747675390372283280) 1000000000000000000) 804218583720825762) 1000000000000000000) 775536117563356309) 1000000000000000000) 833564942618467075) 1000000000000000000) 836386651570269211) 1000000000000000000) 894659553995818062) 1000000000000000000) 324762950665645307) 1000000000000000000) 920462301078566960) 1000000000000000000) 875696495228347363)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4544688200216 1000000000000000000) 327012478347814438) 1000000000000000000) 946338427232072327) 1000000000000000000) 588517783036972822) 1000000000000000000) 968007339541288610) 1000000000000000000) 625720212038446481) 1000000000000000000) 215923513526866671) 1000000000000000000) 198702056269432586) 1000000000000000000) 386675905146990858) 1000000000000000000) 447942589336491158) 1000000000000000000) 775812694894182400))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 371995844169064546) 1000000000000000000) 569079348927949188) 1000000000000000000) 910407900516073049) 1000000000000000000) 850504660032591029) 1000000000000000000) 804565292830531262) 1000000000000000000) 53053621668333175) 1000000000000000000) 292765207241191124) 1000000000000000000) 431006175602807525) 1000000000000000000) 220432033747465737) 1000000000000000000) 46206597831975745) 1000000000000000000) 15318730210344188)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4562371000303 1000000000000000000) 200739591338791505) 1000000000000000000) 561792257865045627) 1000000000000000000) 529018408629329344) 1000000000000000000) 651012196775623947) 1000000000000000000) 14760229550121674) 1000000000000000000) 962162549109848704) 1000000000000000000) 871423810703560556) 1000000000000000000) 64036483609080495) 1000000000000000000) 918890880791902638) 1000000000000000000) 582916319910297600)))]
def g101C : List ColumnInfo := []
def g101D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g101L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g101D3)
  | _ => emptyPacking
def g101I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g101 : Forest := ⟨101, 3, fun i => (g101Y[i]?).getD (0,0), g101C, [[], [96, 82]], g101L, g101I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101P3n0 : block g101 3 0 1 = true := by decide +kernel
theorem g101B3 : block g101 3 0 1 = true := g101P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101T : checkedTables g101 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g101 0 0 0 = true)
  · exact (rfl : block g101 1 0 0 = true)
  · exact (rfl : block g101 2 0 0 = true)
  · exact g101B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g101G : graphValid g101 (boundsBefore K92) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low101 : Lower true (varsX 101) (graphGoal 101) 4 := lower_forest (g:=g101) (i:=0) (hints:=1541) (before_sound K92 V92) g101G g101T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K101 := extendKnown K92 4 [(101,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V101 : Known true K101 := extend_ok (m:=101) V92 low101 (by decide +kernel)

def g105Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 17 1000000000000000000) 770723153120705473) 1000000000000000000) 715702442767738973) 1000000000000000000) 515854844402082810) 1000000000000000000) 864739022351174349) 1000000000000000000) 342935656974321917) 1000000000000000000) 645856622676735704) 1000000000000000000) 724415494733927989) 1000000000000000000) 363929316562005839) 1000000000000000000) 554993503192287379) 1000000000000000000) 821227330288497340) 1000000000000000000) 741187550580535003)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4346833 1000000000000000000) 333212421939445866) 1000000000000000000) 797066454815100340) 1000000000000000000) 200701420090847082) 1000000000000000000) 29919114785900078) 1000000000000000000) 587451091498900968) 1000000000000000000) 251824896563901565) 1000000000000000000) 549979267333275607) 1000000000000000000) 897227562866458023) 1000000000000000000) 927346622963150519) 1000000000000000000) 508773400761859072))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 28 1000000000000000000) 21624508815596631) 1000000000000000000) 185391851859024191) 1000000000000000000) 922895323067705316) 1000000000000000000) 500399005770588605) 1000000000000000000) 595492225418457086) 1000000000000000000) 982624442915526405) 1000000000000000000) 975973064327814871) 1000000000000000000) 649648543378826050) 1000000000000000000) 161452913454785784) 1000000000000000000) 181261621865441069) 1000000000000000000) 926630474494359405)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4451157333 1000000000000000000) 209520065992567600) 1000000000000000000) 196049730662748365) 1000000000000000000) 518254173027411998) 1000000000000000000) 637173540761680473) 1000000000000000000) 549917694874591489) 1000000000000000000) 868694081435203123) 1000000000000000000) 178769749274222486) 1000000000000000000) 761024375253016501) 1000000000000000000) 602941914266131976) 1000000000000000000) 983962380143689728))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 32 1000000000000000000) 960014942945982152) 1000000000000000000) 302176530691322180) 1000000000000000000) 352564458775231487) 1000000000000000000) 98600165666072845) 1000000000000000000) 833950134303952861) 1000000000000000000) 991578283322535064) 1000000000000000000) 973073791285453807) 1000000000000000000) 641308900823425567) 1000000000000000000) 679893213289274066) 1000000000000000000) 573686901019297173) 1000000000000000000) 37865751708318606)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 779398351856475056) 1000000000000000000) 372007481867031796) 1000000000000000000) 151452357498915231) 1000000000000000000) 734338141486050836) 1000000000000000000) 327690880935477295) 1000000000000000000) 860238869168174729) 1000000000000000000) 40978928940467043) 1000000000000000000) 721949585920424608) 1000000000000000000) 81594659022139416) 1000000000000000000) 202688378910630216) 1000000000000000000) 380344057771065344))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 713918141669913451) 1000000000000000000) 975112647976284443) 1000000000000000000) 501047811357184071) 1000000000000000000) 934646561718416774) 1000000000000000000) 773073458481609603) 1000000000000000000) 417637756752144629) 1000000000000000000) 42687057550473529) 1000000000000000000) 810221250288026812) 1000000000000000000) 176693013478375178) 1000000000000000000) 647315039192317189) 1000000000000000000) 333451855522415600)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 784061170623193355) 1000000000000000000) 536178128041752368) 1000000000000000000) 438907580874710609) 1000000000000000000) 929801352980047204) 1000000000000000000) 744662860838905459) 1000000000000000000) 241340137232569659) 1000000000000000000) 263374538842559210) 1000000000000000000) 330341296234876092) 1000000000000000000) 687939706964426581) 1000000000000000000) 210861693995383720) 1000000000000000000) 139588340233011200)))]
def g105C : List ColumnInfo := [(32,0,73,0,4)]
def g105D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g105L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g105D4)
  | _ => emptyPacking
def g105I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g105 : Forest := ⟨105, 4, fun i => (g105Y[i]?).getD (0,0), g105C, [[], [101], [48], [48, 101]], g105L, g105I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105P4n0 : block g105 4 0 1 = true := by decide +kernel
theorem g105B4 : block g105 4 0 1 = true := g105P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105T : checkedTables g105 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g105 0 0 0 = true)
  · exact (rfl : block g105 1 0 0 = true)
  · exact (rfl : block g105 2 0 0 = true)
  · exact (rfl : block g105 3 0 0 = true)
  · exact g105B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105G : graphValid g105 (boundsBefore K101) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low105 : Lower true (varsX 105) (graphGoal 105) 5 := lower_forest (g:=g105) (i:=0) (hints:=3) (before_sound K101 V101) g105G g105T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K105 := extendKnown K101 5 [(105,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V105 : Known true K105 := extend_ok (m:=105) V101 low105 (by decide +kernel)

def g108Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 16 1000000000000000000) 359628702869188897) 1000000000000000000) 895701401739544022) 1000000000000000000) 454756872113461696) 1000000000000000000) 520903646359648282) 1000000000000000000) 123283602082441395) 1000000000000000000) 838485320328708096) 1000000000000000000) 814905251362609769) 1000000000000000000) 329235635103237029) 1000000000000000000) 112558601118368535) 1000000000000000000) 494122566922431149) 1000000000000000000) 424376472260753078)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 297836123587723338 1000000000000000000) 357668588090155616) 1000000000000000000) 330120831089552431) 1000000000000000000) 894332316611952114) 1000000000000000000) 758898736237997875) 1000000000000000000) 785448115803414340) 1000000000000000000) 171756609710981070) 1000000000000000000) 275432840468014747) 1000000000000000000) 739854026628443429) 1000000000000000000) 656990374879991027) 1000000000000000000) 708161746691751680))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 27 1000000000000000000) 466165620413408883) 1000000000000000000) 623058316681986753) 1000000000000000000) 295600987126270554) 1000000000000000000) 709407039301060877) 1000000000000000000) 326246781477860325) 1000000000000000000) 123328565322509924) 1000000000000000000) 10345513755574199) 1000000000000000000) 883028635081581434) 1000000000000000000) 198148844079462770) 1000000000000000000) 600224126117476149) 1000000000000000000) 951017380034108379)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 973521756194000665) 1000000000000000000) 65990026942391176) 1000000000000000000) 79175066054414244) 1000000000000000000) 518790245597747514) 1000000000000000000) 95487838638189035) 1000000000000000000) 989778914927188392) 1000000000000000000) 594640164941124890) 1000000000000000000) 954556769075371926) 1000000000000000000) 448643359070877456) 1000000000000000000) 991644645271101032) 1000000000000000000) 49895263340265472))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 29 1000000000000000000) 867579007990537529) 1000000000000000000) 185730082074947343) 1000000000000000000) 747675390372283280) 1000000000000000000) 804218583720825762) 1000000000000000000) 775536117563356309) 1000000000000000000) 833564942618467075) 1000000000000000000) 836386651570269211) 1000000000000000000) 894659553995818062) 1000000000000000000) 324762950665645307) 1000000000000000000) 920462301078566960) 1000000000000000000) 875696495228347363)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4544688200216 1000000000000000000) 327012478347814438) 1000000000000000000) 946338427232072327) 1000000000000000000) 588517783036972822) 1000000000000000000) 968007339541288610) 1000000000000000000) 625720212038446481) 1000000000000000000) 215923513526866671) 1000000000000000000) 198702056269432586) 1000000000000000000) 386675905146990858) 1000000000000000000) 447942589336491158) 1000000000000000000) 775812694894182400))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 371995844169064546) 1000000000000000000) 569079348927949188) 1000000000000000000) 910407900516073049) 1000000000000000000) 850504660032591029) 1000000000000000000) 804565292830531262) 1000000000000000000) 53053621668333175) 1000000000000000000) 292765207241191124) 1000000000000000000) 431006175602807525) 1000000000000000000) 220432033747465737) 1000000000000000000) 46206597831975745) 1000000000000000000) 15318730210344188)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4562371000303 1000000000000000000) 200739591338791505) 1000000000000000000) 561792257865045627) 1000000000000000000) 529018408629329344) 1000000000000000000) 651012196775623947) 1000000000000000000) 14760229550121674) 1000000000000000000) 962162549109848704) 1000000000000000000) 871423810703560556) 1000000000000000000) 64036483609080495) 1000000000000000000) 918890880791902638) 1000000000000000000) 582916319910297600)))]
def g108C : List ColumnInfo := []
def g108D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g108L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g108D3)
  | _ => emptyPacking
def g108I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g108 : Forest := ⟨108, 3, fun i => (g108Y[i]?).getD (0,0), g108C, [[], [82, 99]], g108L, g108I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g108P3n0 : block g108 3 0 1 = true := by decide +kernel
theorem g108B3 : block g108 3 0 1 = true := g108P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g108T : checkedTables g108 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g108 0 0 0 = true)
  · exact (rfl : block g108 1 0 0 = true)
  · exact (rfl : block g108 2 0 0 = true)
  · exact g108B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g108G : graphValid g108 (boundsBefore K105) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low108 : Lower true (varsX 108) (graphGoal 108) 4 := lower_forest (g:=g108) (i:=0) (hints:=36722176) (before_sound K105 V105) g108G g108T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K108 := extendKnown K105 4 [(108,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V108 : Known true K108 := extend_ok (m:=108) V105 low108 (by decide +kernel)

def g113Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 28 1000000000000000000) 535875448881596570) 1000000000000000000) 406234756207569247) 1000000000000000000) 232300470568293346) 1000000000000000000) 837257289396068669) 1000000000000000000) 988466908926903423) 1000000000000000000) 987648634563199252) 1000000000000000000) 159861392415202286) 1000000000000000000) 202299648619454452) 1000000000000000000) 744764374435000539) 1000000000000000000) 793021023525535437) 1000000000000000000) 302739657130172271)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 1165703577802470 1000000000000000000) 878489205180409180) 1000000000000000000) 850428839451547448) 1000000000000000000) 110608186119614610) 1000000000000000000) 650644631099049030) 1000000000000000000) 573252315760050138) 1000000000000000000) 388446369819138832) 1000000000000000000) 629991131368124033) 1000000000000000000) 410220771204088171) 1000000000000000000) 156478649750665391) 1000000000000000000) 314355711727894016))),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 32 1000000000000000000) 205843682464794029) 1000000000000000000) 592338438764448231) 1000000000000000000) 784486095392037110) 1000000000000000000) 603728699318397711) 1000000000000000000) 535540080941124599) 1000000000000000000) 251152002262928289) 1000000000000000000) 839213644983036700) 1000000000000000000) 963225325213557518) 1000000000000000000) 845797063010630530) 1000000000000000000) 475063097417270965) 1000000000000000000) 984719298073422773)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 596840231834882053 1000000000000000000) 6118637868716833) 1000000000000000000) 298871777917760263) 1000000000000000000) 861419293788115542) 1000000000000000000) 428094316280104283) 1000000000000000000) 221666417037919361) 1000000000000000000) 946282460514481893) 1000000000000000000) 84393840064107010) 1000000000000000000) 696876038879678572) 1000000000000000000) 149416595182065340) 1000000000000000000) 206012601078644736))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 119352098919915515) 1000000000000000000) 412973521237313145) 1000000000000000000) 925922640108283816) 1000000000000000000) 472569949912818311) 1000000000000000000) 940592335934329890) 1000000000000000000) 601891535173165246) 1000000000000000000) 374783140637365159) 1000000000000000000) 425528820666850380) 1000000000000000000) 317485670850196928) 1000000000000000000) 316577838041743960) 1000000000000000000) 765487352079158726)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 674517652324334664) 1000000000000000000) 80644678572817853) 1000000000000000000) 173931561823415548) 1000000000000000000) 10132198951529405) 1000000000000000000) 182810893451001827) 1000000000000000000) 264972973988141650) 1000000000000000000) 416553067302839306) 1000000000000000000) 402932179603388566) 1000000000000000000) 185216976670405103) 1000000000000000000) 996322099199131311) 1000000000000000000) 490425875781910528))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 34 1000000000000000000) 78276454701119263) 1000000000000000000) 870962766599590570) 1000000000000000000) 841723659077620663) 1000000000000000000) 545805949278769671) 1000000000000000000) 508536597274910913) 1000000000000000000) 161102700068912492) 1000000000000000000) 736842345272748137) 1000000000000000000) 65738425516671328) 1000000000000000000) 81017822487992770) 1000000000000000000) 618962114708972766) 1000000000000000000) 332668094473040376)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4455491419 1000000000000000000) 230904882140176426) 1000000000000000000) 991148116216023554) 1000000000000000000) 234511261746283466) 1000000000000000000) 833049534117398811) 1000000000000000000) 967318386423870808) 1000000000000000000) 673806438393799343) 1000000000000000000) 840935373197871385) 1000000000000000000) 869600917721209136) 1000000000000000000) 376021826815212682) 1000000000000000000) 570112826410532864)))]
def g113C : List ColumnInfo := [(32,0,81,0,4)]
def g113D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g113L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g113D4)
  | _ => emptyPacking
def g113I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g113 : Forest := ⟨113, 4, fun i => (g113Y[i]?).getD (0,0), g113C, [[], [100]], g113L, g113I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g113P4n0 : block g113 4 0 1 = true := by decide +kernel
theorem g113B4 : block g113 4 0 1 = true := g113P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g113T : checkedTables g113 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g113 0 0 0 = true)
  · exact (rfl : block g113 1 0 0 = true)
  · exact (rfl : block g113 2 0 0 = true)
  · exact (rfl : block g113 3 0 0 = true)
  · exact g113B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g113G : graphValid g113 (boundsBefore K108) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low113 : Lower true (varsX 113) (graphGoal 113) 5 := lower_forest (g:=g113) (i:=0) (hints:=4) (before_sound K108 V108) g113G g113T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K113 := extendKnown K108 5 [(113,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V113 : Known true K113 := extend_ok (m:=113) V108 low113 (by decide +kernel)

def g120Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 16 1000000000000000000) 659805376316329978) 1000000000000000000) 591035372413664096) 1000000000000000000) 261266172519213287) 1000000000000000000) 282755089412118892) 1000000000000000000) 804444769093128393) 1000000000000000000) 927264867490702740) 1000000000000000000) 793160393589446645) 1000000000000000000) 830689499967516607) 1000000000000000000) 628385364441641352) 1000000000000000000) 659152338792567500) 1000000000000000000) 789961361660032951)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 297836123518377962 1000000000000000000) 15511475681483759) 1000000000000000000) 698530944898862605) 1000000000000000000) 690120117280595273) 1000000000000000000) 55581448236466145) 1000000000000000000) 119911048071326090) 1000000000000000000) 511084154662508461) 1000000000000000000) 923279517513693499) 1000000000000000000) 555332138914380791) 1000000000000000000) 638752308080368096) 1000000000000000000) 308621028727258880))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 27 1000000000000000000) 165988946966267802) 1000000000000000000) 927724346007866679) 1000000000000000000) 489091686720518963) 1000000000000000000) 947555596248590266) 1000000000000000000) 645085614467173327) 1000000000000000000) 34549018160515280) 1000000000000000000) 32090371528737323) 1000000000000000000) 381574770217301855) 1000000000000000000) 682322080756189953) 1000000000000000000) 435194354247339798) 1000000000000000000) 585432490634828506)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 973521756263346041) 1000000000000000000) 408147139351063032) 1000000000000000000) 710764952245104070) 1000000000000000000) 723002444929104355) 1000000000000000000) 798805126639720766) 1000000000000000000) 655315982659276642) 1000000000000000000) 255312619989597499) 1000000000000000000) 306710092029693174) 1000000000000000000) 633165246784940095) 1000000000000000000) 9882712070723963) 1000000000000000000) 449435981304758272))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 29 1000000000000000000) 867579007990537529) 1000000000000000000) 185730082074947343) 1000000000000000000) 747675390372283280) 1000000000000000000) 804218583720825762) 1000000000000000000) 775536117563356309) 1000000000000000000) 833564942618467075) 1000000000000000000) 836386651570269211) 1000000000000000000) 894659553995818062) 1000000000000000000) 324762950665645307) 1000000000000000000) 920462301078566960) 1000000000000000000) 875696495228347363)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4544688200216 1000000000000000000) 327012478347814438) 1000000000000000000) 946338427232072327) 1000000000000000000) 588517783036972822) 1000000000000000000) 968007339541288610) 1000000000000000000) 625720212038446481) 1000000000000000000) 215923513526866671) 1000000000000000000) 198702056269432586) 1000000000000000000) 386675905146990858) 1000000000000000000) 447942589336491158) 1000000000000000000) 775812694894182400))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 371995844169064546) 1000000000000000000) 569079348927949188) 1000000000000000000) 910407900516073049) 1000000000000000000) 850504660032591029) 1000000000000000000) 804565292830531262) 1000000000000000000) 53053621668333175) 1000000000000000000) 292765207241191124) 1000000000000000000) 431006175602807525) 1000000000000000000) 220432033747465737) 1000000000000000000) 46206597831975745) 1000000000000000000) 15318730210344188)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4562371000303 1000000000000000000) 200739591338791505) 1000000000000000000) 561792257865045627) 1000000000000000000) 529018408629329344) 1000000000000000000) 651012196775623947) 1000000000000000000) 14760229550121674) 1000000000000000000) 962162549109848704) 1000000000000000000) 871423810703560556) 1000000000000000000) 64036483609080495) 1000000000000000000) 918890880791902638) 1000000000000000000) 582916319910297600)))]
def g120C : List ColumnInfo := []
def g120D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g120L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g120D3)
  | _ => emptyPacking
def g120I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g120 : Forest := ⟨120, 3, fun i => (g120Y[i]?).getD (0,0), g120C, [[], [99, 84]], g120L, g120I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g120P3n0 : block g120 3 0 1 = true := by decide +kernel
theorem g120B3 : block g120 3 0 1 = true := g120P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g120T : checkedTables g120 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g120 0 0 0 = true)
  · exact (rfl : block g120 1 0 0 = true)
  · exact (rfl : block g120 2 0 0 = true)
  · exact g120B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g120G : graphValid g120 (boundsBefore K113) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low120 : Lower true (varsX 120) (graphGoal 120) 4 := lower_forest (g:=g120) (i:=0) (hints:=53891072) (before_sound K113 V113) g120G g120T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K120 := extendKnown K113 4 [(120,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V120 : Known true K120 := extend_ok (m:=120) V113 low120 (by decide +kernel)

def g61Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 28 1000000000000000000) 28546060103036195) 1000000000000000000) 510067445312861926) 1000000000000000000) 331020180414332048) 1000000000000000000) 131595425111344912) 1000000000000000000) 842274485279307529) 1000000000000000000) 607077515887170186) 1000000000000000000) 25354575562735923) 1000000000000000000) 520316792877374779) 1000000000000000000) 725056891055873694) 1000000000000000000) 973503816721932682) 1000000000000000000) 14931536869419959)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 230 1000000000000000000) 344276443901466934) 1000000000000000000) 896481750501759055) 1000000000000000000) 933479894183465148) 1000000000000000000) 620038901622767366) 1000000000000000000) 268570918064492032) 1000000000000000000) 723273032236103604) 1000000000000000000) 323838851179553332) 1000000000000000000) 109247798661228563) 1000000000000000000) 15432448644218880))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 6 1000000000000000000) 828535129444543443) 1000000000000000000) 161155496428744626) 1000000000000000000) 577944272429768292) 1000000000000000000) 572385740485168955) 1000000000000000000) 797911674098984768) 1000000000000000000) 926645397730880602) 1000000000000000000) 459447300087174012) 1000000000000000000) 253648160738962123) 1000000000000000000) 870808788722233135) 1000000000000000000) 387335119516263045) 1000000000000000000) 755200086000382682)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 263181986125597532) 1000000000000000000) 848317206343202089) 1000000000000000000) 835295275548940810) 1000000000000000000) 95351606489636357) 1000000000000000000) 593714101310853920) 1000000000000000000) 742054645948813640) 1000000000000000000) 141405881803226853) 1000000000000000000) 726210616596063375) 1000000000000000000) 469336402956239355) 1000000000000000000) 880278886545551302) 1000000000000000000) 626566657571553280))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 30 1000000000000000000) 834284129958619748) 1000000000000000000) 203994038171345420) 1000000000000000000) 868864455859583035) 1000000000000000000) 162581675055702867) 1000000000000000000) 983979050004131252) 1000000000000000000) 876789466018375743) 1000000000000000000) 651995569553991846) 1000000000000000000) 127595608927172267) 1000000000000000000) 734608710910819279) 1000000000000000000) 926865484541057619) 1000000000000000000) 322874205921230051)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4455506291 1000000000000000000) 95716816460307993) 1000000000000000000) 665990074805975820) 1000000000000000000) 728263203562197285) 1000000000000000000) 52254940206932846) 1000000000000000000) 527104547022513477) 1000000000000000000) 673440563108823934) 1000000000000000000) 625587365684384436) 1000000000000000000) 876081886377787903) 1000000000000000000) 379970375676412217) 1000000000000000000) 987053833345302528))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 2 1000000000000000000) 363929359536710758) 1000000000000000000) 662618946319752596) 1000000000000000000) 994139785008385862) 1000000000000000000) 275500425571529875) 1000000000000000000) 865353260860381202) 1000000000000000000) 948935731681173651) 1000000000000000000) 78723705671716472) 1000000000000000000) 295393158627577342) 1000000000000000000) 523160811556128888) 1000000000000000000) 911733653065525080) 1000000000000000000) 358345723051229436)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4455508415 1000000000000000000) 645661952879835310) 1000000000000000000) 20178928639946989) 1000000000000000000) 219549817720304561) 1000000000000000000) 254459525613258391) 1000000000000000000) 203536945022463417) 1000000000000000000) 526065598774389415) 1000000000000000000) 933428149814953084) 1000000000000000000) 75462238010039210) 1000000000000000000) 330068128281636641) 1000000000000000000) 741655287950999552))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 35 1000000000000000000) 889835740208284806) 1000000000000000000) 758781276147273102) 1000000000000000000) 208738797667190819) 1000000000000000000) 861027834242816524) 1000000000000000000) 935312776986983373) 1000000000000000000) 132125416905559797) 1000000000000000000) 181841792457821765) 1000000000000000000) 802037544533906321) 1000000000000000000) 294856433614698049) 1000000000000000000) 700577436585430884) 1000000000000000000) 314296651337432832)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 272525860054979373) 1000000000000000000) 8406242746040264) 1000000000000000000) 138245054767284358) 1000000000000000000) 26149090509419027) 1000000000000000000) 810331357381697639) 1000000000000000000) 671707805452664099) 1000000000000000000) 144362740561265426) 1000000000000000000) 531814239746470847) 1000000000000000000) 481450828540885598) 1000000000000000000) 37723843058258222) 1000000000000000000) 775634531809492992))),
    (0x0, 0x0)]
def g61C : List ColumnInfo := [(0,4,41,16,5), (4,0,57,0,5), (8,0,53,0,4), (16,0,41,0,4), (16,4,41,0,4), (32,0,29,0,4)]
def g61D4 (j : Nat) : Nat := if j = 0 then 0x4fd5102 else 0
def g61D5 (j : Nat) : Nat := if j = 0 then (OfNat.ofNat (Nat.add (Nat.mul 19971476397 1000000000000000000) 209908630637444354)) else 0
def g61D6 (j : Nat) : Nat := if j = 0 then 0x2c68819f else 0
def g61L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g61D4)
  | 5 => (3, 1, 3, 0, 0, 5, 0, g61D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g61D6)
  | _ => emptyPacking
def g61I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x0 else 0) tag
  | 6, tag => lookupShort 3 8 1 5 2 1 (fun j => if j=0 then 0x713d0020094 else 0) tag
  | _, _ => none
def g61 : Forest := ⟨61, 6, fun i => (g61Y[i]?).getD (0,0), g61C, [[], [83]], g61L, g61I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P4n0 : block g61 4 0 1 = true := by decide +kernel
theorem g61B4 : block g61 4 0 1 = true := g61P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P5n0 : block g61 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P5n2 : block g61 5 2 1 = true := by decide +kernel
theorem g61B5 : block g61 5 0 3 = true := (@block_merge g61 5 0 2 1 g61P5n0 g61P5n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P6n0 : block g61 6 0 1 = true := by decide +kernel
theorem g61B6 : block g61 6 0 1 = true := g61P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61T : checkedTables g61 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g61 0 0 0 = true)
  · exact (rfl : block g61 1 0 0 = true)
  · exact (rfl : block g61 2 0 0 = true)
  · exact (rfl : block g61 3 0 0 = true)
  · exact g61B4
  · exact g61B5
  · exact g61B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61G : graphValid g61 (boundsBefore K120) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low61 : Lower true (varsX 61) (graphGoal 61) 7 := lower_forest (g:=g61) (i:=0) (hints:=1027) (before_sound K120 V120) g61G g61T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K61 := extendKnown K120 7 [(61,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V61 : Known true K61 := extend_ok (m:=61) V120 low61 (by decide +kernel)

def g93Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 25 1000000000000000000) 522195483767763760) 1000000000000000000) 896794206948577986) 1000000000000000000) 139848203200912583) 1000000000000000000) 438111594956244085) 1000000000000000000) 473908158505205465) 1000000000000000000) 558350903011126937) 1000000000000000000) 148736060764803182) 1000000000000000000) 945137461843605366) 1000000000000000000) 6294566523782312) 1000000000000000000) 182208730399052528) 1000000000000000000) 479085755844875703)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 272452865460605833) 1000000000000000000) 531583002204618205) 1000000000000000000) 668737510286708819) 1000000000000000000) 108537376393682576) 1000000000000000000) 74538188149233878) 1000000000000000000) 923384588220055601) 1000000000000000000) 963119017590795819) 1000000000000000000) 418287133761592363) 1000000000000000000) 755916722224441866) 1000000000000000000) 44330657342897157) 1000000000000000000) 212869223369408512))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 30 1000000000000000000) 626517782027581919) 1000000000000000000) 419853549496557365) 1000000000000000000) 671494193638323129) 1000000000000000000) 381098161776706589) 1000000000000000000) 170855881662298453) 1000000000000000000) 536265052791794376) 1000000000000000000) 933785526941080396) 1000000000000000000) 939102300136993429) 1000000000000000000) 979170786664407094) 1000000000000000000) 296133679926660251) 1000000000000000000) 871374172257412826)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 14742 1000000000000000000) 38964571154410756) 1000000000000000000) 390896721370219733) 1000000000000000000) 351038931995134640) 1000000000000000000) 51310457658955860) 1000000000000000000) 189453497459846850) 1000000000000000000) 90846413803491522) 1000000000000000000) 892964244254065605) 1000000000000000000) 656859275558841750) 1000000000000000000) 379988247908450304))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 2 1000000000000000000) 259170302620216289) 1000000000000000000) 408357147109285470) 1000000000000000000) 136441404530798348) 1000000000000000000) 9824029365095557) 1000000000000000000) 235273124263725576) 1000000000000000000) 819238821030635210) 1000000000000000000) 236280548296887348) 1000000000000000000) 804266817203913304) 1000000000000000000) 319258828265302744) 1000000000000000000) 518538998616996284) 1000000000000000000) 820820435200932067)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 1 1000000000000000000) 37378768555062245) 1000000000000000000) 116556894607939972) 1000000000000000000) 596745446239445678) 1000000000000000000) 19545286413149601) 1000000000000000000) 925382492178607355) 1000000000000000000) 679445955378810796) 1000000000000000000) 98542608658228323) 1000000000000000000) 413054826793969245) 1000000000000000000) 838401887356479588) 1000000000000000000) 506955305090809856))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 35 1000000000000000000) 898961474647792329) 1000000000000000000) 543703236542110412) 1000000000000000000) 852756837276684845) 1000000000000000000) 991382843491890280) 1000000000000000000) 242088602317193241) 1000000000000000000) 271053411306399815) 1000000000000000000) 135524114008273204) 1000000000000000000) 896494483037649347) 1000000000000000000) 728369678878793134) 1000000000000000000) 395270979146468174) 1000000000000000000) 589066769919344892)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 1 1000000000000000000) 37378892220233497) 1000000000000000000) 587380006776883094) 1000000000000000000) 180529572635254080) 1000000000000000000) 775397085745696651) 1000000000000000000) 435788369470509860) 1000000000000000000) 988967216036757682) 1000000000000000000) 825941769276228895) 1000000000000000000) 325848045052410909) 1000000000000000000) 575780978872040207) 1000000000000000000) 37160972496142336))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 253911104571536924) 1000000000000000000) 682348633048599714) 1000000000000000000) 978354050666544984) 1000000000000000000) 709735986970934164) 1000000000000000000) 68269619670863000) 1000000000000000000) 627024850968519201) 1000000000000000000) 353827368887781277) 1000000000000000000) 847257276939447914) 1000000000000000000) 994420600683797637) 1000000000000000000) 140181462935066369) 1000000000000000000) 487181296600874752)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 8702163 1000000000000000000) 836931019924681973) 1000000000000000000) 548053680067377765) 1000000000000000000) 887728132969090467) 1000000000000000000) 803668656461216117) 1000000000000000000) 486240642379566968) 1000000000000000000) 110258466861760562) 1000000000000000000) 434450590666137774) 1000000000000000000) 227451182544678958) 1000000000000000000) 351877833132647752) 1000000000000000000) 482374878605869056)))]
def g93C : List ColumnInfo := [(1,0,92,0,5), (4,0,89,0,5), (8,0,85,0,5), (16,0,77,0,5)]
def g93D6 (j : Nat) : Nat := if j = 0 then 0xe411f else 0
def g93L : Nat → Packing
  | 6 => (1, 0, 2, 0, 0, 1, 0, g93D6)
  | _ => emptyPacking
def g93I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g93 : Forest := ⟨93, 6, fun i => (g93Y[i]?).getD (0,0), g93C, [[], [64, 50]], g93L, g93I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93P6n0 : block g93 6 0 1 = true := by decide +kernel
theorem g93B6 : block g93 6 0 1 = true := g93P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93T : checkedTables g93 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g93 0 0 0 = true)
  · exact (rfl : block g93 1 0 0 = true)
  · exact (rfl : block g93 2 0 0 = true)
  · exact (rfl : block g93 3 0 0 = true)
  · exact (rfl : block g93 4 0 0 = true)
  · exact (rfl : block g93 5 0 0 = true)
  · exact g93B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93G : graphValid g93 (boundsBefore K61) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low93 : Lower true (varsX 93) (graphGoal 93) 7 := lower_forest (g:=g93) (i:=0) (hints:=1027) (before_sound K61 V61) g93G g93T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K93 := extendKnown K61 7 [(93,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V93 : Known true K93 := extend_ok (m:=93) V61 low93 (by decide +kernel)

def g109Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 36 1000000000000000000) 690398829447924250) 1000000000000000000) 512093041093248452) 1000000000000000000) 306763358321553618) 1000000000000000000) 467682449893796117) 1000000000000000000) 555996982590812553) 1000000000000000000) 957833227734302285) 1000000000000000000) 705634713075461465) 1000000000000000000) 547085455779367245) 1000000000000000000) 501369766787075513) 1000000000000000000) 508895742723168440) 1000000000000000000) 451565095060428207)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 878693890999769 1000000000000000000) 86129500151655120) 1000000000000000000) 617105058545945707) 1000000000000000000) 56925777375330536) 1000000000000000000) 177819649924275367) 1000000000000000000) 482550926441170478) 1000000000000000000) 366815771901381536) 1000000000000000000) 166289344502079386) 1000000000000000000) 751838690331328512))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 13 1000000000000000000) 410448778845708083) 1000000000000000000) 562742310396852320) 1000000000000000000) 172687204660225397) 1000000000000000000) 902110087391400200) 1000000000000000000) 685314782036899992) 1000000000000000000) 119212435365443130) 1000000000000000000) 87809819380589917) 1000000000000000000) 939498121867309752) 1000000000000000000) 457413716161510679) 1000000000000000000) 767063878852337305) 1000000000000000000) 318345492560832202)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 271942 1000000000000000000) 587486019448909960) 1000000000000000000) 744730074162445792) 1000000000000000000) 122051527051667287) 1000000000000000000) 832442114963403828) 1000000000000000000) 871184134925849914) 1000000000000000000) 280124871405484947) 1000000000000000000) 456933733165910982) 1000000000000000000) 838085203198689381) 1000000000000000000) 56100605919559629) 1000000000000000000) 475483280937582592))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 18 1000000000000000000) 872576613892051768) 1000000000000000000) 991659982191444261) 1000000000000000000) 216352524287864324) 1000000000000000000) 881677014900492448) 1000000000000000000) 692589522049666389) 1000000000000000000) 28548563572533737) 1000000000000000000) 856270551681911235) 1000000000000000000) 164421867513678950) 1000000000000000000) 94515759871799412) 1000000000000000000) 700343641878249170) 1000000000000000000) 434930965776988403)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 15458150092 1000000000000000000) 68154684680910845) 1000000000000000000) 684431693893426900) 1000000000000000000) 493929506910522662) 1000000000000000000) 722848072299425713) 1000000000000000000) 182533508305788887) 1000000000000000000) 256939825098835510) 1000000000000000000) 100643781972216172) 1000000000000000000) 178777310180058052) 1000000000000000000) 489784219895070720))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 23 1000000000000000000) 883241717306341000) 1000000000000000000) 121138915185625857) 1000000000000000000) 946437279104959491) 1000000000000000000) 115297916443133397) 1000000000000000000) 975667640567718261) 1000000000000000000) 385495832030621235) 1000000000000000000) 168193140305031402) 1000000000000000000) 883049512044272822) 1000000000000000000) 392043330748762476) 1000000000000000000) 860463917710823923) 1000000000000000000) 206302241673675004)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 784064592453928510) 1000000000000000000) 685402666622266228) 1000000000000000000) 311132237065324353) 1000000000000000000) 575351592002428892) 1000000000000000000) 575091472822796267) 1000000000000000000) 324341186912107123) 1000000000000000000) 915048643693571844) 1000000000000000000) 534764167067211504) 1000000000000000000) 716709500349718071) 1000000000000000000) 993957564682774441) 1000000000000000000) 790054201521340416))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 783774877405092165) 1000000000000000000) 761309633934593044) 1000000000000000000) 475311112161784093) 1000000000000000000) 977416925157003235) 1000000000000000000) 183774436056533628) 1000000000000000000) 97202159765813216) 1000000000000000000) 13882711863510021) 1000000000000000000) 739283062223136651) 1000000000000000000) 330421918297921857) 1000000000000000000) 230606761218169236) 1000000000000000000) 996778523524857600)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 784065733063539030) 1000000000000000000) 929562972864259607) 1000000000000000000) 129487111279473226) 1000000000000000000) 90731133306911456) 1000000000000000000) 99027045635766191) 1000000000000000000) 384417245910500502) 1000000000000000000) 386121548469878280) 1000000000000000000) 297482619125484778) 1000000000000000000) 76605215914032254) 1000000000000000000) 729595355654729529) 1000000000000000000) 490894525636280320)))]
def g109C : List ColumnInfo := [(0,4,41,64,5), (1,0,108,0,4), (4,0,105,0,5), (8,0,101,0,4), (32,0,77,0,5), (64,0,41,0,4), (64,4,41,0,4)]
def g109D4 (j : Nat) : Nat := if j = 0 then 0x57d4d02 else 0
def g109D5 (j : Nat) : Nat := if j = 0 then 0x210808fd02 else 0
def g109D6 (j : Nat) : Nat := if j = 0 then 0x1ac6881df else 0
def g109L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g109D4)
  | 5 => (1, 1, 3, 0, 0, 1, 0, g109D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g109D6)
  | _ => emptyPacking
def g109I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x40 else 0) tag
  | 6, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x0 else 0) tag
  | _, _ => none
def g109 : Forest := ⟨109, 6, fun i => (g109Y[i]?).getD (0,0), g109C, [[], [48]], g109L, g109I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109P4n0 : block g109 4 0 1 = true := by decide +kernel
theorem g109B4 : block g109 4 0 1 = true := g109P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109P5n0 : block g109 5 0 1 = true := by decide +kernel
theorem g109B5 : block g109 5 0 1 = true := g109P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109P6n0 : block g109 6 0 1 = true := by decide +kernel
theorem g109B6 : block g109 6 0 1 = true := g109P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109T : checkedTables g109 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g109 0 0 0 = true)
  · exact (rfl : block g109 1 0 0 = true)
  · exact (rfl : block g109 2 0 0 = true)
  · exact (rfl : block g109 3 0 0 = true)
  · exact g109B4
  · exact g109B5
  · exact g109B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109G : graphValid g109 (boundsBefore K93) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low109 : Lower true (varsX 109) (graphGoal 109) 7 := lower_forest (g:=g109) (i:=0) (hints:=1539) (before_sound K93 V93) g109G g109T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K109 := extendKnown K93 7 [(109,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V109 : Known true K109 := extend_ok (m:=109) V93 low109 (by decide +kernel)

def g117Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 27 1000000000000000000) 122283331866271179) 1000000000000000000) 71805303626568114) 1000000000000000000) 804369729781430864) 1000000000000000000) 396625609572312891) 1000000000000000000) 175009267593666708) 1000000000000000000) 133664009882188381) 1000000000000000000) 108374880647090292) 1000000000000000000) 808486378825430063) 1000000000000000000) 986716939623771491) 1000000000000000000) 192076757270296962) 1000000000000000000) 557826075332367805)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 878693890999769 1000000000000000000) 86129500151655120) 1000000000000000000) 617105058545945707) 1000000000000000000) 56925777375330536) 1000000000000000000) 177819649924275367) 1000000000000000000) 482550926441170478) 1000000000000000000) 366815771901381536) 1000000000000000000) 166289344502079386) 1000000000000000000) 751838690331328512))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 32 1000000000000000000) 546725398426068157) 1000000000000000000) 81839436104204466) 1000000000000000000) 834875381435354338) 1000000000000000000) 795532073680130907) 1000000000000000000) 964503021941198021) 1000000000000000000) 640919008031000574) 1000000000000000000) 166966130100344451) 1000000000000000000) 260247320332253783) 1000000000000000000) 136220095533881652) 1000000000000000000) 453573258065865180) 1000000000000000000) 775193045942626006)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 64836165305615422 1000000000000000000) 908601688189263497) 1000000000000000000) 352160973429485473) 1000000000000000000) 962946962175271373) 1000000000000000000) 999584501332137036) 1000000000000000000) 960851430942230131) 1000000000000000000) 943240195691569261) 1000000000000000000) 212091490597932107) 1000000000000000000) 263691575958248573) 1000000000000000000) 343590667763318784))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 8825858822179484) 1000000000000000000) 127644117434401524) 1000000000000000000) 884100149246063206) 1000000000000000000) 124314017801764603) 1000000000000000000) 261450076007960615) 1000000000000000000) 826234254061293401) 1000000000000000000) 4644874883858455) 1000000000000000000) 779040439244381180) 1000000000000000000) 183621704216712628) 1000000000000000000) 555130176107106094) 1000000000000000000) 90156810803378407)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 271942 1000000000000000000) 587486003990767239) 1000000000000000000) 694300286752998439) 1000000000000000000) 41334581019946406) 1000000000000000000) 560395447448498701) 1000000000000000000) 126629042906827423) 1000000000000000000) 549798771787221905) 1000000000000000000) 942717164205627168) 1000000000000000000) 351295842821578797) 1000000000000000000) 639339007475823585) 1000000000000000000) 817641698574991360))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 746974222609391712) 1000000000000000000) 729746119633072005) 1000000000000000000) 615729286268807236) 1000000000000000000) 772137591283555541) 1000000000000000000) 599921962645421499) 1000000000000000000) 438462886757329718) 1000000000000000000) 65964158757879307) 1000000000000000000) 131010522490742725) 1000000000000000000) 243137096385544089) 1000000000000000000) 784528820158853031) 1000000000000000000) 683328591077015800)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 784064592453928510) 1000000000000000000) 685402682080412634) 1000000000000000000) 869985126060255118) 1000000000000000000) 910155472841799425) 1000000000000000000) 344952154521631437) 1000000000000000000) 626664729712297) 1000000000000000000) 240391703871838220) 1000000000000000000) 722793348581513916) 1000000000000000000) 47590448993460999) 1000000000000000000) 566972494974552986) 1000000000000000000) 695613504586514432))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 783774877405092165) 1000000000000000000) 761309633934593044) 1000000000000000000) 475311112161784093) 1000000000000000000) 977416925157003235) 1000000000000000000) 183774436056533628) 1000000000000000000) 97202159765813216) 1000000000000000000) 13882711863510021) 1000000000000000000) 739283062223136651) 1000000000000000000) 330421918297921857) 1000000000000000000) 230606761218169236) 1000000000000000000) 996778523524857600)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 784065733063539030) 1000000000000000000) 929562972864259607) 1000000000000000000) 129487111279473226) 1000000000000000000) 90731133306911456) 1000000000000000000) 99027045635766191) 1000000000000000000) 384417245910500502) 1000000000000000000) 386121548469878280) 1000000000000000000) 297482619125484778) 1000000000000000000) 76605215914032254) 1000000000000000000) 729595355654729529) 1000000000000000000) 490894525636280320)))]
def g117C : List ColumnInfo := [(0,32,84,1,5), (1,0,84,0,4), (1,32,84,0,4), (4,0,113,0,5), (16,0,101,0,4), (32,0,85,0,5), (64,0,53,0,4)]
def g117D4 (j : Nat) : Nat := if j = 0 then 0x5d85524 else 0
def g117D5 (j : Nat) : Nat := if j = 0 then 0x2a1808fd24 else 0
def g117D6 (j : Nat) : Nat := if j = 0 then 0x1ac6881df else 0
def g117L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g117D4)
  | 5 => (1, 1, 3, 0, 0, 1, 0, g117D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g117D6)
  | _ => emptyPacking
def g117I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x4 else 0) tag
  | 6, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x60 else 0) tag
  | _, _ => none
def g117 : Forest := ⟨117, 6, fun i => (g117Y[i]?).getD (0,0), g117C, [[], [100]], g117L, g117I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g117P4n0 : block g117 4 0 1 = true := by decide +kernel
theorem g117B4 : block g117 4 0 1 = true := g117P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g117P5n0 : block g117 5 0 1 = true := by decide +kernel
theorem g117B5 : block g117 5 0 1 = true := g117P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g117P6n0 : block g117 6 0 1 = true := by decide +kernel
theorem g117B6 : block g117 6 0 1 = true := g117P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g117T : checkedTables g117 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g117 0 0 0 = true)
  · exact (rfl : block g117 1 0 0 = true)
  · exact (rfl : block g117 2 0 0 = true)
  · exact (rfl : block g117 3 0 0 = true)
  · exact g117B4
  · exact g117B5
  · exact g117B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g117G : graphValid g117 (boundsBefore K109) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low117 : Lower true (varsX 117) (graphGoal 117) 7 := lower_forest (g:=g117) (i:=0) (hints:=1028) (before_sound K109 V109) g117G g117T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K117 := extendKnown K109 7 [(117,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V117 : Known true K117 := extend_ok (m:=117) V109 low117 (by decide +kernel)

def g121Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 27 1000000000000000000) 124086825337715757) 1000000000000000000) 44420821360803691) 1000000000000000000) 218710734218491346) 1000000000000000000) 117452617290532336) 1000000000000000000) 765963838753467375) 1000000000000000000) 22313620678378884) 1000000000000000000) 178322130977944074) 1000000000000000000) 229438105035826933) 1000000000000000000) 274931312589777935) 1000000000000000000) 500073443860211821) 1000000000000000000) 375682940392287087)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 272452865460605833) 1000000000000000000) 531583002204618205) 1000000000000000000) 668737510077211845) 1000000000000000000) 177172699240776286) 1000000000000000000) 530349680752699233) 1000000000000000000) 965413583012894160) 1000000000000000000) 259704264873433279) 1000000000000000000) 437726897076863418) 1000000000000000000) 150393212036352785) 1000000000000000000) 911643584696869689) 1000000000000000000) 445901211396997120))),
    (0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 32 1000000000000000000) 548655993606072896) 1000000000000000000) 933668550594274966) 1000000000000000000) 857765124381299177) 1000000000000000000) 508592167385717888) 1000000000000000000) 148759550848271126) 1000000000000000000) 617544779318244022) 1000000000000000000) 269003846973080616) 1000000000000000000) 60817586132909675) 1000000000000000000) 319604352133953701) 1000000000000000000) 914739939958823273) 1000000000000000000) 255820967113313717)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 1757387991496462 1000000000000000000) 155667712320243832) 1000000000000000000) 313608778009984931) 1000000000000000000) 960261264931920630) 1000000000000000000) 240443774577690604) 1000000000000000000) 202448527137434169) 1000000000000000000) 887949510427310393) 1000000000000000000) 937696404249419986) 1000000000000000000) 456810703772712960))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4 1000000000000000000) 518272168623009965) 1000000000000000000) 346226306615991125) 1000000000000000000) 216443170270909994) 1000000000000000000) 411463047692621008) 1000000000000000000) 964002942739981560) 1000000000000000000) 786667467751763810) 1000000000000000000) 524496011060561754) 1000000000000000000) 681739110535561173) 1000000000000000000) 543762172254747082) 1000000000000000000) 598103311754186251) 1000000000000000000) 885667002380513734)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 123665185994 1000000000000000000) 513302459306346727) 1000000000000000000) 364059996216946391) 1000000000000000000) 993245842402611543) 1000000000000000000) 315601578400432131) 1000000000000000000) 124419650965446874) 1000000000000000000) 953603279416872103) 1000000000000000000) 3063608772137974) 1000000000000000000) 973827104377971572) 1000000000000000000) 456310809487736832))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 33 1000000000000000000) 525324085726512749) 1000000000000000000) 397138025357826279) 1000000000000000000) 315375591443309388) 1000000000000000000) 131309352687036252) 1000000000000000000) 762482217931826660) 1000000000000000000) 514117040195008805) 1000000000000000000) 765581502859417516) 1000000000000000000) 735707037082569303) 1000000000000000000) 921087850812719780) 1000000000000000000) 47673047005424811) 1000000000000000000) 126354682207732216)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 8702163 1000000000000000000) 836931143589882710) 1000000000000000000) 98563322117644839) 1000000000000000000) 624287783930200181) 1000000000000000000) 745967638055908078) 1000000000000000000) 976949403092711445) 1000000000000000000) 776858335274638603) 1000000000000000000) 315331283379609339) 1000000000000000000) 24482504767393984) 1000000000000000000) 779493663527986153) 1000000000000000000) 327927208284520448))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 235223345574001939) 1000000000000000000) 674428818370804883) 1000000000000000000) 566570018223029665) 1000000000000000000) 568015639645124020) 1000000000000000000) 414844252639166179) 1000000000000000000) 226059919519247578) 1000000000000000000) 202188012618433662) 1000000000000000000) 637232624886166438) 1000000000000000000) 453189694422728785) 1000000000000000000) 537494014582621200) 1000000000000000000) 922583735570791936)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 8702164 1000000000000000000) 874309788479729476) 1000000000000000000) 623888615738907543) 1000000000000000000) 817244673464025142) 1000000000000000000) 196663036895807465) 1000000000000000000) 802447274783970938) 1000000000000000000) 300183673792215157) 1000000000000000000) 733284727921161571) 1000000000000000000) 517511014575354672) 1000000000000000000) 925613827457073584) 1000000000000000000) 831168919568908288)))]
def g121C : List ColumnInfo := [(8,0,113,0,5), (16,0,105,0,5), (32,0,89,0,5), (64,0,57,0,5)]
def g121D6 (j : Nat) : Nat := if j = 0 then 0xe411f else 0
def g121L : Nat → Packing
  | 6 => (1, 0, 2, 0, 0, 1, 0, g121D6)
  | _ => emptyPacking
def g121I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g121 : Forest := ⟨121, 6, fun i => (g121Y[i]?).getD (0,0), g121C, [[], [99, 84]], g121L, g121I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g121P6n0 : block g121 6 0 1 = true := by decide +kernel
theorem g121B6 : block g121 6 0 1 = true := g121P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g121T : checkedTables g121 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g121 0 0 0 = true)
  · exact (rfl : block g121 1 0 0 = true)
  · exact (rfl : block g121 2 0 0 = true)
  · exact (rfl : block g121 3 0 0 = true)
  · exact (rfl : block g121 4 0 0 = true)
  · exact (rfl : block g121 5 0 0 = true)
  · exact g121B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g121G : graphValid g121 (boundsBefore K117) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low121 : Lower true (varsX 121) (graphGoal 121) 7 := lower_forest (g:=g121) (i:=0) (hints:=3) (before_sound K117 V117) g121G g121T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K121 := extendKnown K117 7 [(121,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V121 : Known true K121 := extend_ok (m:=121) V117 low121 (by decide +kernel)

def g124Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 25 1000000000000000000) 972891835214861073) 1000000000000000000) 874043929012203150) 1000000000000000000) 697046294553351104) 1000000000000000000) 992352860058870426) 1000000000000000000) 94031647190546924) 1000000000000000000) 504337491672556036) 1000000000000000000) 182015182927231620) 1000000000000000000) 32737774659403067) 1000000000000000000) 238498868222269967) 1000000000000000000) 346217287668874402) 1000000000000000000) 581555519788772059)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 4455506291 1000000000000000000) 94703751135874618) 1000000000000000000) 183140980993001080) 1000000000000000000) 633932649580308951) 1000000000000000000) 417939289170773102) 1000000000000000000) 578224588996772954) 1000000000000000000) 452131043837329419) 1000000000000000000) 812268801779746033) 1000000000000000000) 122922321370183062) 1000000000000000000) 301801679778656189) 1000000000000000000) 330718288840228864))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 8 1000000000000000000) 211429789823861252) 1000000000000000000) 261753134667369621) 1000000000000000000) 95344886554428199) 1000000000000000000) 775148920611379065) 1000000000000000000) 64911401540514630) 1000000000000000000) 541215959475257394) 1000000000000000000) 172239255132876907) 1000000000000000000) 327110409358324912) 1000000000000000000) 270856913173930188) 1000000000000000000) 518418784515593161) 1000000000000000000) 10380315672818542)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 1013064841366876 1000000000000000000) 138740805798458038) 1000000000000000000) 697118803570612786) 1000000000000000000) 462234498068267442) 1000000000000000000) 918160425698835548) 1000000000000000000) 370657878303444122) 1000000000000000000) 266934942657513963) 1000000000000000000) 96263156430012732) 1000000000000000000) 445533808437035070) 1000000000000000000) 341079611402616832))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 29 1000000000000000000) 787769251833730595) 1000000000000000000) 371109338963737316) 1000000000000000000) 909750477603083645) 1000000000000000000) 928058187392624947) 1000000000000000000) 457600877886216763) 1000000000000000000) 6303635509117631) 1000000000000000000) 4477333303189655) 1000000000000000000) 261191745107113941) 1000000000000000000) 377815535650075564) 1000000000000000000) 43883251568591586) 1000000000000000000) 156791869952900211)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 9343873929381840 1000000000000000000) 162115166568638656) 1000000000000000000) 268816122731243261) 1000000000000000000) 618716683554062414) 1000000000000000000) 556911968069884209) 1000000000000000000) 599566630215778218) 1000000000000000000) 974765194807995009) 1000000000000000000) 192681584947582863) 1000000000000000000) 574675635707090947) 1000000000000000000) 944309670140366946) 1000000000000000000) 2106735879258112))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 1 1000000000000000000) 167912355965408869) 1000000000000000000) 710750718653914763) 1000000000000000000) 898009524143815131) 1000000000000000000) 721759296813726538) 1000000000000000000) 120921064154193214) 1000000000000000000) 525523353956307236) 1000000000000000000) 624417149956513968) 1000000000000000000) 448074457118939255) 1000000000000000000) 258254325543850356) 1000000000000000000) 474039672525563899) 1000000000000000000) 597108767658852476)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 9343878384890255 1000000000000000000) 806764054124040360) 1000000000000000000) 461869513656748575) 1000000000000000000) 847454196790719586) 1000000000000000000) 243575948463517708) 1000000000000000000) 234184715589733747) 1000000000000000000) 10950356246397877) 1000000000000000000) 589518138621793939) 1000000000000000000) 573139457529971985) 1000000000000000000) 86961303863018996) 1000000000000000000) 71994030680965120))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 37 1000000000000000000) 85852743779586695) 1000000000000000000) 710649503813110935) 1000000000000000000) 304869058531761550) 1000000000000000000) 414768963000619862) 1000000000000000000) 679744973693171361) 1000000000000000000) 555537794630426211) 1000000000000000000) 636148348173024269) 1000000000000000000) 649356246042544408) 1000000000000000000) 559762919626976582) 1000000000000000000) 138271417125392065) 1000000000000000000) 75533606729809792)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 263181986125597532) 1000000000000000000) 847304141501835213) 1000000000000000000) 696554469750482771) 1000000000000000000) 398244711439004002) 1000000000000000000) 821214934531438322) 1000000000000000000) 641060034885393769) 1000000000000000000) 659477983089256964) 1000000000000000000) 875724250939629991) 1000000000000000000) 983773609020952823) 1000000000000000000) 280830667476875868) 1000000000000000000) 445295789079527424)))]
def g124C : List ColumnInfo := [(0,32,84,8,5), (4,0,120,0,4), (8,0,84,0,4), (8,32,84,0,4), (16,0,108,0,4), (32,0,92,0,5)]
def g124D4 (j : Nat) : Nat := if j = 0 then 0x5b89504 else 0
def g124D5 (j : Nat) : Nat := if j = 0 then (OfNat.ofNat (Nat.add (Nat.mul 49539372286 1000000000000000000) 275381268920466690)) else 0
def g124D6 (j : Nat) : Nat := if j = 0 then 0x2c68819f else 0
def g124L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g124D4)
  | 5 => (3, 1, 3, 0, 0, 5, 0, g124D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g124D6)
  | _ => emptyPacking
def g124I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => lookupShort 1 2 1 3 1 0 (fun j => if j=0 then 0x40 else 0) tag
  | 6, tag => lookupShort 3 8 1 5 2 1 (fun j => if j=0 then 0x2ac08941000 else 0) tag
  | _, _ => none
def g124 : Forest := ⟨124, 6, fun i => (g124Y[i]?).getD (0,0), g124C, [[], [66]], g124L, g124I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124P4n0 : block g124 4 0 1 = true := by decide +kernel
theorem g124B4 : block g124 4 0 1 = true := g124P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124P5n0 : block g124 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124P5n2 : block g124 5 2 1 = true := by decide +kernel
theorem g124B5 : block g124 5 0 3 = true := (@block_merge g124 5 0 2 1 g124P5n0 g124P5n2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124P6n0 : block g124 6 0 1 = true := by decide +kernel
theorem g124B6 : block g124 6 0 1 = true := g124P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124T : checkedTables g124 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g124 0 0 0 = true)
  · exact (rfl : block g124 1 0 0 = true)
  · exact (rfl : block g124 2 0 0 = true)
  · exact (rfl : block g124 3 0 0 = true)
  · exact g124B4
  · exact g124B5
  · exact g124B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124G : graphValid g124 (boundsBefore K121) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low124 : Lower true (varsX 124) (graphGoal 124) 7 := lower_forest (g:=g124) (i:=0) (hints:=36852736) (before_sound K121 V121) g124G g124T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K124 := extendKnown K121 7 [(124,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V124 : Known true K124 := extend_ok (m:=124) V121 low124 (by decide +kernel)

def g125Y : Array (Bits × Bits) := #[((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 25 1000000000000000000) 515406583251779856) 1000000000000000000) 160885864890784243) 1000000000000000000) 775166983974842624) 1000000000000000000) 718795240556120407) 1000000000000000000) 779604760858478491) 1000000000000000000) 250088595356121797) 1000000000000000000) 38217851380630789) 1000000000000000000) 333806478043628614) 1000000000000000000) 798695094017098876) 1000000000000000000) 399734080037064990) 1000000000000000000) 990600359946578871)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 25711008 1000000000000000000) 708143832990689851) 1000000000000000000) 829784623776468405) 1000000000000000000) 219917781301985280))),
    (0x0, 0x0),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 30 1000000000000000000) 618487899895146901) 1000000000000000000) 228382886573837316) 1000000000000000000) 899863391177847746) 1000000000000000000) 77908641490405732) 1000000000000000000) 6790125052954723) 1000000000000000000) 317740755099212807) 1000000000000000000) 113496208442070222) 1000000000000000000) 587652917805711562) 1000000000000000000) 944969809442043421) 1000000000000000000) 275031008523933524) 1000000000000000000) 428247971684528858)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 3351951982 1000000000000000000) 485647786327798892) 1000000000000000000) 148549686854682900) 1000000000000000000) 514811988173383803) 1000000000000000000) 673356036433510447) 1000000000000000000) 387111918430980415) 1000000000000000000) 392852797833504043) 1000000000000000000) 469903690506192025) 1000000000000000000) 652208214573318144))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 36 1000000000000000000) 21750470469496733) 1000000000000000000) 471171675156689521) 1000000000000000000) 890164094182292690) 1000000000000000000) 676098493924149814) 1000000000000000000) 48591163495976819) 1000000000000000000) 475487309520567358) 1000000000000000000) 987695659485326088) 1000000000000000000) 857277311053704347) 1000000000000000000) 465498874192684565) 1000000000000000000) 376077598500547062) 1000000000000000000) 775597049243909347)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 661055968790248 1000000000000000000) 305384092461303747) 1000000000000000000) 923945815491406673) 1000000000000000000) 977848388356225720) 1000000000000000000) 538658290115547708) 1000000000000000000) 306643816891933153) 1000000000000000000) 366953445851922432))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 124187268079635432) 1000000000000000000) 21158272717011478) 1000000000000000000) 240725732586674657) 1000000000000000000) 910861972820268353) 1000000000000000000) 705129303522045267) 1000000000000000000) 936430650468829279) 1000000000000000000) 560708749429917012) 1000000000000000000) 201645297153408096) 1000000000000000000) 45069323164956106) 1000000000000000000) 276744598198628107) 1000000000000000000) 190234548558348540)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 7547924 1000000000000000000) 849643079352531126) 1000000000000000000) 676327262888327592) 1000000000000000000) 890032404955701206) 1000000000000000000) 51344819201926577) 1000000000000000000) 443257165207823333) 1000000000000000000) 373374952803407769) 1000000000000000000) 264550693348543485) 1000000000000000000) 369277608769960629) 1000000000000000000) 263954714160005120))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 271357915352109745) 1000000000000000000) 312450828238945357) 1000000000000000000) 398606183966028821) 1000000000000000000) 345018914704109456) 1000000000000000000) 233682082440611640) 1000000000000000000) 113402406624853543) 1000000000000000000) 480585473638101412) 1000000000000000000) 509833525327451297) 1000000000000000000) 473344684163856737) 1000000000000000000) 197526750258935537) 1000000000000000000) 915108582704021248)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 272525864510470792) 1000000000000000000) 239311124410699268) 1000000000000000000) 356969205441736384) 1000000000000000000) 318268261950294322) 1000000000000000000) 75798205836638873) 1000000000000000000) 49163942970996146) 1000000000000000000) 554733078230549230) 1000000000000000000) 363133567059894577) 1000000000000000000) 779843892436079528) 1000000000000000000) 385326058823439406) 1000000000000000000) 559552664825233408))),
    ((OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 272525828866437459) 1000000000000000000) 897435422725167953) 1000000000000000000) 771453166092170742) 1000000000000000000) 994026832662055705) 1000000000000000000) 439568584685109951) 1000000000000000000) 323976138265742968) 1000000000000000000) 805742554171022744) 1000000000000000000) 453356939352402479) 1000000000000000000) 562957813812838861) 1000000000000000000) 834301108974133785) 1000000000000000000) 275544972795314176)), (OfNat.ofNat (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 38 1000000000000000000) 272525864510487788) 1000000000000000000) 655081260942761485) 1000000000000000000) 480292719028844712) 1000000000000000000) 974082451408169019) 1000000000000000000) 407215913005839843) 1000000000000000000) 718901014829532809) 1000000000000000000) 523358380471346436) 1000000000000000000) 400284833445584733) 1000000000000000000) 78112782548024338) 1000000000000000000) 956030790573881933) 1000000000000000000) 719986099617529856)))]
def g125C : List ColumnInfo := [(1,0,124,0,7), (4,0,121,0,7), (8,0,117,0,7), (16,0,109,0,7), (32,0,93,0,7), (64,0,61,0,7)]
def g125D8 (j : Nat) : Nat := if j = 0 then 0x58d1033f else 0
def g125L : Nat → Packing
  | 8 => (1, 0, 3, 0, 0, 1, 0, g125D8)
  | _ => emptyPacking
def g125I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g125 : Forest := ⟨125, 8, fun i => (g125Y[i]?).getD (0,0), g125C, [[], [96, 82, 67]], g125L, g125I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P8n0 : block g125 8 0 1 = true := by decide +kernel
theorem g125B8 : block g125 8 0 1 = true := g125P8n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125T : checkedTables g125 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g125 0 0 0 = true)
  · exact (rfl : block g125 1 0 0 = true)
  · exact (rfl : block g125 2 0 0 = true)
  · exact (rfl : block g125 3 0 0 = true)
  · exact (rfl : block g125 4 0 0 = true)
  · exact (rfl : block g125 5 0 0 = true)
  · exact (rfl : block g125 6 0 0 = true)
  · exact (rfl : block g125 7 0 0 = true)
  · exact g125B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125G : graphValid g125 (boundsBefore K124) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low125 : Lower true (varsX 125) (graphGoal 125) 9 := lower_forest (g:=g125) (i:=0) (hints:=1027) (before_sound K124 V124) g125G g125T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def removed : List (Sig × Row × Row) := [(sevenInputs.getD 1 zero, 16, 18)]

theorem restricted : Lower true sevenInputs graph 10 := by
  have h := lift_ok (u := true) (ms := fixRows 2 0) (T := graph) (raw := sevenInputs)
    (base := varsX 125) (G := graphGoal 125) (xs := removed)
    (by decide +kernel) graph_proper (proper_of _ (by decide +kernel)) low125
  exact h

theorem excluded : Impossible true graph 9 sevenInputs.toFinset := by
  intro k small run
  have steps := list_run run sevenInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (sevenInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := restricted q bank built hit
  omega

open PEqualNP.MetaComplexity
def MonotoneBasis (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

theorem asMonotone (C : Circuit) (fit : FanInTwo C)
    (comp : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ M : Circuit, MonotoneBasis M ∧ M.size ≤ C.size ∧
      ∀ x : Fin 7 → Bool, M.eval (List.ofFn x) = target x := by
  obtain ⟨gates, output, legal, bound, computes⟩ :=
    replaceShort excluded C.gates C.output (fun g hg => fit g hg) comp
  exact ⟨⟨gates, output⟩, legal, bound, computes⟩
end PEqualNP.Outside.L_meta_121634.Core

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_121634.Restriction

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end PEqualNP.Outside.L_meta_121634.Restriction

namespace PEqualNP.Outside.L_meta_121634.Restriction

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

end PEqualNP.Outside.L_meta_121634.Restriction

namespace PEqualNP.Outside.L_meta_121634.Restriction

open PEqualNP.CircuitLowerBounds

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.L_meta_121634.Restriction

namespace PEqualNP.Outside.L_meta_121634.Restriction.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PEqualNP.Outside.L_meta_121634.Restriction.PermInputs

namespace PEqualNP.Outside.L_meta_121634

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Restriction.PermInputs

def graph (x : Fin 8 → Bool) : Bool := (x 0 && x 4) || (x 0 && x 5) || (x 0 && x 6) || (x 0 && x 7) || (x 1 && x 5) || (x 1 && x 6) || (x 1 && x 7) || (x 2 && x 6) || (x 2 && x 7) || (x 3 && x 6) || (x 3 && x 7) || (x 4 && x 5) || (x 4 && x 7) || (x 6 && x 7)

def restrictOrder : Fin 8 → Fin 8 := ![0, 1, 2, 7, 3, 5, 4, 6]
def reordered (x : Fin 8 → Bool) := graph (x ∘ restrictOrder)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem edge_agrees : ∀ x : Fin 8 → Bool, decide (∃ i < ([0, 4, 0, 5, 1, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) = graph x := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem restrict_to_core {s : ℕ} (h : HasCircuitSize 8 graph (s + 1)) :
    HasCircuitSize 7 Core.target s := by
  have rel := relabel_size restrictOrder graph (s + 1) h
  change HasCircuitSize 8 reordered (s + 1) at rel
  have cut := Restriction.gate_elim 7 reordered false s
    ⟨fun i => decide (i = 4), by decide +kernel⟩
    ⟨fun _ => true, fun _ => false, by decide +kernel⟩ rel
  have ident : (fun y : Fin 7 → Bool => reordered (Fin.snoc y false)) = Core.target :=
    funext (by decide +kernel)
  rwa [ident] at cut

def inputMap : Fin 7 → Fin 9 := ![0, 1, 8, 4, 6, 5, 7]
def twinGate : Gate := ⟨GateOp.or, [2, 3]⟩
def extendedInput (x : Fin 8 → Bool) : Fin 9 → Bool := Fin.snoc x (x 2 || x 3)

def extend (C : Circuit) : Circuit :=
  let R := relabel 7 9 inputMap C
  ⟨twinGate :: R.gates, R.output⟩

theorem extend_size (C : Circuit) : (extend C).size = C.size + 1 := by
  simp [extend, relabel, Circuit.size]

theorem extend_basis (C : Circuit) (legal : Core.MonotoneBasis C) :
    Core.MonotoneBasis (extend C) := by
  intro g hg
  change g ∈ twinGate :: C.gates.map (relGate 7 9 inputMap) at hg
  rcases List.mem_cons.mp hg with rfl | mapped
  · simp [twinGate]
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mapped
    exact ⟨(legal d hd).1, by simpa only [relGate, List.length_map] using (legal d hd).2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem initial_values : ∀ x : Fin 8 → Bool,
    step (List.ofFn x) twinGate = List.ofFn (extendedInput x) := by
  decide +kernel

theorem extend_eval (C : Circuit) (x : Fin 8 → Bool) :
    (extend C).eval (List.ofFn x) = C.eval (List.ofFn (extendedInput x ∘ inputMap)) := by
  change ((C.gates.map (relGate 7 9 inputMap)).foldl step
    (step (List.ofFn x) twinGate)).getD (wmap 7 9 inputMap C.output) false = _
  rw [initial_values]
  exact (rel_fold 7 9 inputMap C.gates _ _ (rel_init 7 9 inputMap (extendedInput x))).2.2 C.output

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem merge_agrees : ∀ x : Fin 8 → Bool, Core.target (extendedInput x ∘ inputMap) = graph x := by
  decide +kernel

end PEqualNP.Outside.L_meta_121634

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_121634 in
theorem PEqualNP.Outside.L_meta_121634 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 0, 5, 1, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 0, 5, 1, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o legal _ computes
  cases gates with
  | nil => exact ⟨[], o, by simp, le_rfl, computes⟩
  | cons g gs =>
    have h8 : HasCircuitSize 8 graph (gs.length + 1) := by
      refine ⟨⟨g :: gs, o⟩, fun t ht => legal t ht, le_rfl, ?_⟩
      intro x
      exact (computes x).trans (edge_agrees x)
    obtain ⟨D, fit, bound, evalD⟩ := restrict_to_core h8
    obtain ⟨M, mono, sizeM, evalM⟩ := Core.asMonotone D fit evalD
    have budget : (extend M).size ≤ gs.length + 1 := by
      rw [extend_size]
      omega
    refine ⟨(extend M).gates, (extend M).output, extend_basis M mono, budget, ?_⟩
    intro x
    exact (extend_eval M x).trans ((evalM _).trans ((merge_agrees x).trans (edge_agrees x).symm))
