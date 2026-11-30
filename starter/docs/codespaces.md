# GitHub Codespaces

Run the starter in a cloud machine from your browser: nothing to install, and
no Git or Docker on your computer. Status: untested so far.

## What you need to know first

- **A GitHub account.** Free personal accounts include 120 core-hours of
  Codespaces a month (30 hours on the 4-core machine the starter needs) and
  15 GB-month of storage. GitHub stops your codespaces when either runs out,
  unless you add a payment method. See
  [GitHub's Codespaces billing](https://docs.github.com/en/billing/concepts/product-billing/github-codespaces).
- **Machine size:** the starter needs 4 cores and 16 GB of memory; GitHub
  offers that machine (with 32 GB of disk) when you create the codespace.
- **Storage counts while the codespace exists, even when stopped.** The
  starter's codespace uses about 25 GB, so delete it when you are done
  (at [github.com/codespaces](https://github.com/codespaces)); your changes
  are lost unless you commit and push them first.

## Start

1. To keep your work, first make your own copy of the repository with
   GitHub's **Use this template** button, and use your copy below.
2. On the repository's page, choose **Code → Codespaces → Create codespace
   on main**, or use the **Open in GitHub Codespaces** button in the
   [README](../README.md). If asked, choose the 4-core machine.
3. Wait for the codespace to open in the browser: it downloads the starter's
   image and copies about 8 GB of compiled Lean libraries, which takes several
   minutes the first time.
4. In the terminal at the bottom of the window (**Terminal → New Terminal** if
   none is open):

   ```bash
   just verify
   ```

   It takes a few minutes. It succeeded if it ends without an `error:` line
   and returns to the prompt (`echo $?` then prints `0`); its last lines
   include `popcount128 PASS`.

## Stop, resume, and clean up

- A codespace stops by itself after 30 minutes without activity; stopped
  codespaces keep their files but not their compute charge.
- Resume from [github.com/codespaces](https://github.com/codespaces).
- Commit and push your changes from the codespace (`git commit`, `git push`,
  or VS Code's Source Control view) before deleting it.
