Ancillary files for "The finest visible partition of a sparse network"

three_communities.py     exact certificate used in the proof of Lemma 12.5 (Appendix D).
                         Python 3, standard library only, a few seconds.
                         Run:  python3 -B three_communities.py
gaussian_thresholds.py   floating-point values of the constants tau_{q,r} (Table 2, Figure 2, right).
                         Not rigorous, not used in any proof.  Needs numpy >= 2.0 and scipy.
                         Run:  python3 -B gaussian_thresholds.py
branch_zero.csv          floating-point data of Figure 2, left: for each q and lambda the number
                         lambda^2 * dhat(q,lambda), where dhat is the density at which the Bethe
                         potential vanishes on the branch of symmetric solutions that starts at
                         the trivial one, with an estimate of the numerical error.
                         Computed by population dynamics.  Not rigorous, not used in any proof.
