(** Compatibility layer for the [Coq.Arith.*] lemma names that were deprecated
    in Coq 8.16 and removed from the standard library afterwards.  Each lemma
    below restates the historical statement verbatim and derives it from its
    modern [Nat.*] counterpart, so that the proof scripts of this development
    keep working unchanged. *)

Require Import Arith Lia.

Lemma plus_comm : forall n m : nat, n + m = m + n.
Proof. exact Nat.add_comm. Qed.

Lemma plus_assoc : forall n m p : nat, n + (m + p) = n + m + p.
Proof. exact Nat.add_assoc. Qed.

Lemma plus_assoc_reverse : forall n m p : nat, n + m + p = n + (m + p).
Proof. intros; symmetry; apply Nat.add_assoc. Qed.

Lemma plus_Snm_nSm : forall n m : nat, S n + m = n + S m.
Proof. exact Nat.add_succ_comm. Qed.

Lemma plus_reg_l : forall n m p : nat, p + n = p + m -> n = m.
Proof. intros n m p; apply Nat.add_cancel_l. Qed.

Lemma plus_minus : forall n m p : nat, n = m + p -> p = n - m.
Proof. intros; lia. Qed.

Lemma plus_lt_reg_l : forall n m p : nat, p + n < p + m -> n < m.
Proof. intros; lia. Qed.

Lemma mult_comm : forall n m : nat, n * m = m * n.
Proof. exact Nat.mul_comm. Qed.

Lemma mult_assoc : forall n m p : nat, n * (m * p) = n * m * p.
Proof. exact Nat.mul_assoc. Qed.

Lemma mult_assoc_reverse : forall n m p : nat, n * m * p = n * (m * p).
Proof. intros; symmetry; apply Nat.mul_assoc. Qed.

Lemma mult_plus_distr_r : forall n m p : nat, (n + m) * p = n * p + m * p.
Proof. exact Nat.mul_add_distr_r. Qed.

Lemma mult_minus_distr_r : forall n m p : nat, (n - m) * p = n * p - m * p.
Proof. exact Nat.mul_sub_distr_r. Qed.

Lemma mult_1_r : forall n : nat, n * 1 = n.
Proof. exact Nat.mul_1_r. Qed.

Lemma mult_S_lt_compat_l : forall n m p : nat, m < p -> S n * m < S n * p.
Proof.
  intros n m p H; apply Nat.mul_lt_mono_pos_l; [apply Nat.lt_0_succ | exact H].
Qed.

Lemma minus_n_O : forall n : nat, n = n - 0.
Proof. intros; symmetry; apply Nat.sub_0_r. Qed.

Lemma minus_n_n : forall n : nat, 0 = n - n.
Proof. intros; symmetry; apply Nat.sub_diag. Qed.

Lemma minus_plus : forall n m : nat, n + m - n = m.
Proof. intros; lia. Qed.

Lemma minus_Sn_m : forall n m : nat, m <= n -> S (n - m) = S n - m.
Proof. intros; lia. Qed.

Lemma le_trans : forall n m p : nat, n <= m -> m <= p -> n <= p.
Proof. exact Nat.le_trans. Qed.

Lemma le_antisym : forall n m : nat, n <= m -> m <= n -> n = m.
Proof. exact Nat.le_antisymm. Qed.

Lemma le_lt_trans : forall n m p : nat, n <= m -> m < p -> n < p.
Proof. exact Nat.le_lt_trans. Qed.

Lemma le_plus_minus : forall n m : nat, n <= m -> m = n + (m - n).
Proof. intros; lia. Qed.

Lemma le_plus_minus_r : forall n m : nat, n <= m -> n + (m - n) = m.
Proof. intros; lia. Qed.

Lemma lt_trans : forall n m p : nat, n < m -> m < p -> n < p.
Proof. exact Nat.lt_trans. Qed.

Lemma lt_le_trans : forall n m p : nat, n < m -> m <= p -> n < p.
Proof. exact Nat.lt_le_trans. Qed.

Lemma lt_le_weak : forall n m : nat, n < m -> n <= m.
Proof. exact Nat.lt_le_incl. Qed.

Lemma lt_S_n : forall n m : nat, S n < S m -> n < m.
Proof. intros n m; apply Nat.succ_lt_mono. Qed.

Lemma lt_asym : forall n m : nat, n < m -> ~ m < n.
Proof. exact Nat.lt_asymm. Qed.

Lemma lt_O_minus_lt : forall n m : nat, 0 < n - m -> m < n.
Proof. intros; lia. Qed.

Lemma gt_Sn_O : forall n : nat, S n > 0.
Proof. exact Nat.lt_0_succ. Qed.
